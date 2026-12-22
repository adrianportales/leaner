//! Explicit W05 inventories. Neither project JSON nor a captured file selects
//! an executable, a package installation or the output directory.
use super::{Args, problem};
use leaner::project::{
    Edge, EmitMode, FileKind, FileView, LoadPlan, ProjectBuild, ProjectCompiler, ProjectSnapshot,
    SnapshotRequest, Toolchain, TranslationArtifact, TranslationTarget,
};
use leaner::{CompileOptions, Diagnostic};
use serde::Deserialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::env;
use std::fs::File;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

type Result<T> = std::result::Result<T, Vec<Diagnostic>>;

#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub(super) enum Operation {
    /// Report TypeScript writes and every reachable static request on stdout
    Inventory,
    /// Generate a manifest on stdout or publish it to an existing directory
    Translate,
    /// Regenerate and check --expect DIGEST in -o DIR without writing it
    Freshness,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Input {
    path: String,
    kind: FileKind,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Resolution {
    from: String,
    specifier: String,
    to: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Spec {
    schema: String,
    entry: String,
    roots: Vec<String>,
    files: Vec<Input>,
    #[serde(default)]
    probes: Vec<Input>,
    #[serde(default)]
    edges: Vec<Resolution>,
    #[serde(default)]
    configs: Vec<String>,
    mode: Option<EmitMode>,
}

impl Spec {
    fn parse(bytes: &[u8], name: &str) -> Result<Self> {
        // Decode the typed input first to reject duplicate and unknown keys.
        // Serde also accepts positional structs and tagged unit variants.
        // The CLI file format requires JSON objects and string tags.
        let error = |e| problem("CLI_USAGE", name, e);
        let spec: Self = serde_json::from_slice(bytes).map_err(error)?;
        let json: Value = serde_json::from_slice(bytes).map_err(error)?;
        let wrong_shape = ["files", "probes", "edges"]
            .iter()
            .filter_map(|key| json[key].as_array())
            .flatten()
            .any(|row| !row.is_object() || row.get("kind").is_some_and(|v| !v.is_string()));
        if spec.schema != "LeanerProject/1.0"
            || !json.is_object()
            || wrong_shape
            || json.get("mode").is_some_and(|m| !m.is_string())
        {
            return Err(problem(
                "CLI_USAGE",
                name,
                "Expected a LeanerProject/1.0 object with named fields and string tags.",
            ));
        }
        Ok(spec)
    }

    fn request(self, tools: Toolchain) -> SnapshotRequest {
        let files = |inputs: Vec<Input>| inputs.into_iter().map(|f| (f.path, f.kind)).collect();
        SnapshotRequest {
            entry: self.entry,
            roots: self.roots,
            files: files(self.files),
            probes: files(self.probes),
            edges: self
                .edges
                .into_iter()
                .map(|e| Edge {
                    from: e.from,
                    specifier: e.specifier.encode_utf16().collect(),
                    to: e.to,
                })
                .collect(),
            configs: self.configs,
            tools,
            aliases: vec![],
            environment: vec![],
            runtime: vec![],
        }
    }
}

fn read_spec(root: &Path, name: &str) -> Result<Vec<u8>> {
    let bytes = FileView::capture(root, &[name], &[])
        .and_then(|view| view.read(name).map(|data| data.map(<[u8]>::to_vec)))
        .map_err(|e| problem("CLI_IO", name, e))?;
    bytes.ok_or_else(|| problem("CLI_IO", name, "Missing project inventory."))
}

fn compiler() -> Result<ProjectCompiler> {
    let node = env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join(format!("node{}", env::consts::EXE_SUFFIX)))
        .find(|path| path.is_file())
        .ok_or_else(|| {
            problem(
                "CLI_PROJECT",
                "node",
                "Expected Node on an absolute PATH entry.",
            )
        })?;
    let package = env::var_os("LEANER_TYPESCRIPT")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("node_modules/typescript"));
    ProjectCompiler::new(&node, &package).map_err(|e| problem("CLI_PROJECT", "typescript", e))
}

fn producer() -> io::Result<String> {
    let mut hash = Sha256::new();
    io::copy(&mut File::open(env::current_exe()?)?, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

fn stdout(bytes: &[u8]) -> Result<()> {
    io::stdout()
        .lock()
        .write_all(bytes)
        .map_err(|e| problem("CLI_IO", "<stdout>", e))
}

fn report(value: Value) -> Result<()> {
    let mut bytes = serde_json::to_vec(&value).expect("JSON report");
    bytes.push(b'\n');
    stdout(&bytes)
}

fn inventory(snapshot: &ProjectSnapshot, build: &ProjectBuild, plan: &LoadPlan) -> Value {
    let writes: Vec<_> = build
        .bundle
        .outputs
        .iter()
        .map(|write| {
            json!({
                "path":write.path,"kind":write.kind,"digest":write.digest,"sources":write.sources,
            })
        })
        .collect();
    json!({
        "schema":"ProjectInventory/1.0", "snapshot":snapshot.request_digest(),
        "status":if plan.is_closed() {"closed"} else {"blocked"},
        "compiler":{
            "request":build.request,"facts":build.facts_digest,"bundle":build.bundle_digest,
            "mode":build.facts.mode, "diagnostics":build.facts.diagnostics,
            "edges":build.facts.edges,"probes":build.facts.probes,
            "emitSkipped":build.bundle.emit_skipped,"blockers":build.bundle.blockers,
            "missing":build.bundle.missing,"origins":build.bundle.origins,"writes":writes,
        },
        "loadPlan":plan,
    })
}

fn check_files(dir: &str, check: io::Result<()>) -> Result<()> {
    check.map_err(|e| {
        let code = match e.kind() {
            io::ErrorKind::NotFound | io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof => {
                "CLI_STALE"
            }
            _ => "CLI_IO",
        };
        problem(code, dir, e)
    })
}

fn finish(
    artifact: &TranslationArtifact,
    dir: Option<&str>,
    expected: Option<&str>,
    deployed: Option<&str>,
    revalidate: impl FnOnce() -> Result<()>,
) -> Result<()> {
    let Some(dir) = dir else {
        revalidate()?;
        return stdout(artifact.bytes());
    };
    let status = if let Some(expected) = expected {
        if artifact.digest() != expected {
            return Err(problem(
                "CLI_STALE",
                dir,
                "Regenerated manifest differs from the requested digest.",
            ));
        }
        check_files(dir, artifact.verify(Path::new(dir)))?;
        if let Some(root) = deployed {
            check_files(root, artifact.verify_deployment(Path::new(root)))?;
        }
        revalidate()?;
        "fresh"
    } else {
        let staged = artifact
            .stage(Path::new(dir))
            .map_err(|e| problem("CLI_IO", dir, e))?;
        revalidate()?;
        if let Err(e) = staged.publish() {
            if e.kind() != io::ErrorKind::AlreadyExists {
                return Err(problem("CLI_IO", dir, e));
            }
            check_files(dir, artifact.verify(Path::new(dir)))?;
        }
        "published"
    };
    let mut receipt =
        json!({"schema":"ProjectReceipt/1.0","digest":artifact.digest(),"status":status});
    if deployed.is_some() {
        receipt["deployment"] = json!("matched");
    }
    report(receipt)
}

pub(super) fn run(args: &Args, operation: Operation) -> Result<ExitCode> {
    let invalid = |message| problem("CLI_USAGE", "leaner", message);
    let output = args.output.as_deref().filter(|s| *s != "-");
    match operation {
        Operation::Freshness => {
            if output.is_none()
                || !args.expect.as_deref().is_some_and(|s| {
                    s.len() == 64
                        && s.bytes()
                            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
                })
            {
                return Err(invalid(
                    "Freshness requires -o DIR and --expect with a lowercase SHA-256 digest.",
                ));
            }
        }
        _ if args.deployed.is_some() => {
            return Err(invalid("--deployed requires --project freshness."));
        }
        _ if args.expect.is_some() => {
            return Err(invalid("--expect requires --project freshness."));
        }
        Operation::Inventory if output.is_some() || args.heap || args.namespace != "Generated" => {
            return Err(invalid(
                "Inventory reports the static graph on stdout. Omit -o DIR, --heap and --namespace.",
            ));
        }
        _ => (),
    }
    let input = Path::new(&args.input);
    let name = input
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|n| *n != "-")
        .ok_or_else(|| invalid("Expected a project inventory file."))?;
    let root = input
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let bytes = read_spec(root, name)?;
    let spec = Spec::parse(&bytes, name)?;
    let mode = spec.mode.unwrap_or(EmitMode::Standard);
    let producer = producer().map_err(|e| problem("CLI_IO", "leaner", e))?;
    let driver = compiler()?;
    let request = spec.request(driver.tools().clone());
    let capture = || ProjectSnapshot::capture(root, &request, &producer);
    let snapshot = capture().map_err(|e| problem("CLI_PROJECT", name, e))?;
    // Check the live inputs at the publication boundary, including negative
    // probes and the inventory itself. Never update the generation on error.
    let revalidate = || {
        if compiler()?.tools() != driver.tools()
            || read_spec(root, name)? != bytes
            || capture()
                .map_err(|e| problem("CLI_PROJECT", name, e))?
                .request_digest()
                != snapshot.request_digest()
        {
            return Err(problem(
                "CLI_STALE",
                name,
                "Project inputs changed during generation.",
            ));
        }
        Ok(())
    };
    if operation == Operation::Inventory {
        let (build, plan) = driver.inventory(&snapshot, mode)?;
        revalidate()?;
        report(inventory(&snapshot, &build, &plan))?;
        return Ok(if plan.is_closed() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }
    let options = CompileOptions {
        file_name: request.entry.clone(),
        namespace: args.namespace.clone(),
        numbers: args.numbers,
    };
    let target = if args.heap {
        TranslationTarget::Heap
    } else {
        TranslationTarget::JavaScript
    };
    let artifact = driver.manifest_artifact(&snapshot, mode, &options, target, &producer)?;
    finish(
        &artifact,
        output,
        args.expect.as_deref(),
        args.deployed.as_deref(),
        revalidate,
    )?;
    Ok(ExitCode::SUCCESS)
}
