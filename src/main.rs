mod project_cli;
mod verify;

use clap::{Parser, builder::NonEmptyStringValueParser, error::ErrorKind};
use leaner::{
    CompileOptions, Diagnostic, NumberMode, compile, compile_javascript, compile_javascript_heap,
    compile_javascript_heap_modules, compile_javascript_modules, compile_javascript_script,
    javascript_certificate, javascript_heap_certificate,
};
use same_file::Handle;
use std::env;
use std::fmt::Display;
use std::fs::{self, Permissions};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;

/// Translate a UTF-8 TypeScript module, JavaScript module or script to Lean 4. Use - to read stdin.
#[derive(Parser)]
#[command(
    name = "leaner",
    version,
    disable_version_flag = true,
    after_help = "Exit codes: 0 success, 1 translation, verification or freshness failed, 2 usage or environment error."
)]
struct Args {
    #[arg(value_name = "INPUT", value_parser = NonEmptyStringValueParser::new())]
    input: String,

    /// Use INPUT as a LeanerProject/1.0 file. With translate, -o names an output directory
    #[arg(long, value_enum, conflicts_with_all = ["javascript", "module", "script", "certify", "verify", "numbers", "check"])]
    project: Option<project_cli::Operation>,

    /// Expected manifest SHA-256 for freshness, elaborate or certify (requires -o DIR)
    #[arg(long, requires = "project", value_name = "DIGEST")]
    expect: Option<String>,

    /// Also compare reachable JavaScript under DIR when checking a project digest
    #[arg(long, requires = "project", value_name = "DIR", value_parser = NonEmptyStringValueParser::new())]
    deployed: Option<String>,

    /// Parse as a strict ECMAScript module (automatic for .js and .mjs)
    #[arg(long)]
    javascript: bool,

    /// Translate JavaScript with reference identity, lexical closures and a shared heap
    #[arg(long)]
    heap: bool,

    /// Parse an ECMAScript script with a global object and directive prologues (implies --heap)
    #[arg(long, conflicts_with_all = ["module", "certify"])]
    script: bool,

    /// Supply a dependency by logical ID relative to the entry directory (repeatable)
    #[arg(long, value_name = "ID=FILE", conflicts_with = "certify")]
    module: Vec<String>,

    /// Require a Lean-checked exact-byte JavaScript certificate (implies --verify)
    #[arg(long)]
    certify: bool,

    /// Write Lean to FILE atomically (default stdout)
    #[arg(short, long, value_name = "FILE", value_parser = NonEmptyStringValueParser::new())]
    output: Option<String>,

    /// Validate without writing. With -o, compare exact output bytes
    #[arg(long)]
    check: bool,

    /// Check generated code with Lean 4 (LEAN executable or lean)
    #[arg(long)]
    verify: bool,

    /// Set the Lean namespace
    #[arg(long, value_name = "NAME", default_value = "Generated")]
    namespace: String,

    /// Choose binary64 (js), forbid numbers (reject), or approximate integers (int)
    #[arg(long, value_name = "MODE", default_value = "js", value_parser = parse_numbers)]
    numbers: NumberMode,

    /// Report failures as a JSON array on stderr
    #[arg(long)]
    json: bool,

    /// Show the version
    #[arg(short, long, action = clap::ArgAction::Version)]
    version: (),
}

fn parse_numbers(mode: &str) -> Result<NumberMode, &'static str> {
    match mode {
        "js" => Ok(NumberMode::Js),
        "int" => Ok(NumberMode::Int),
        "reject" => Ok(NumberMode::Reject),
        _ => Err("--numbers accepts js, reject or int."),
    }
}

fn problem(code: &str, file: &str, message: impl Display) -> Vec<Diagnostic> {
    vec![Diagnostic {
        code: code.into(),
        file_name: file.into(),
        message: message.to_string(),
        line: 1,
        column: 1,
    }]
}

fn lean_error(file: &str, error: verify::Error) -> Vec<Diagnostic> {
    match error {
        verify::Error::Environment(e) => {
            problem("CLI_LEAN", file, format!("Could not run Lean: {e}"))
        }
        verify::Error::Rejected(message) => problem("CLI_VERIFY", file, message),
    }
}

fn report(diagnostics: &[Diagnostic], json: bool) -> ExitCode {
    if json {
        eprintln!("{}", serde_json::to_string(diagnostics).unwrap());
    } else {
        for d in diagnostics {
            eprintln!(
                "{}:{}:{}: {} {}",
                d.file_name, d.line, d.column, d.code, d.message
            );
        }
    }
    match diagnostics[0].code.as_str() {
        "CLI_VERIFY" | "CLI_STALE" => ExitCode::FAILURE,
        code if code.starts_with("CLI_") => ExitCode::from(2),
        _ => ExitCode::FAILURE,
    }
}

fn output_permissions(input: &str, output: &str) -> io::Result<Option<Permissions>> {
    let metadata = match fs::symlink_metadata(output) {
        Ok(metadata) => metadata,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    if !metadata.is_file() {
        return Err(io::Error::other("Expected a regular output file."));
    }
    // Compare file identities even when the input comes from a redirected stdin.
    let original = if input == "-" {
        Handle::stdin()?
    } else {
        Handle::from_path(input)?
    };
    if original == Handle::from_path(output)? {
        return Err(io::Error::other("Output refers to the input file."));
    }
    Ok(Some(metadata.permissions()))
}

fn write_atomic(target: &Path, code: &str, permissions: Option<Permissions>) -> io::Result<()> {
    let mut builder = tempfile::Builder::new();
    builder.prefix(".leaner-").suffix(".tmp");
    #[cfg(unix)]
    let permissions = {
        use std::os::unix::fs::PermissionsExt;
        let mode = permissions.map_or(0o666, |p| p.mode() & 0o777);
        Some(Permissions::from_mode(mode))
    };
    if let Some(permissions) = permissions {
        builder.permissions(permissions);
    }
    // The sibling temporary file is removed on error. The rename stays on one filesystem.
    let mut temp = builder.tempfile_in(target.parent().unwrap_or(Path::new(".")))?;
    temp.write_all(code.as_bytes())?;
    temp.persist(target)?;
    Ok(())
}

fn link(
    dependencies: &[String],
    source: &str,
    options: &CompileOptions,
    output: Option<&str>,
    heap: bool,
) -> Result<String, Vec<Diagnostic>> {
    let entry = Path::new(&options.file_name)
        .file_name()
        .and_then(|s| s.to_str())
        .ok_or_else(|| {
            problem(
                "CLI_USAGE",
                &options.file_name,
                "Expected an entry file name.",
            )
        })?;
    let mut files = Vec::new();
    for pair in dependencies {
        let Some((id, path)) = pair
            .split_once('=')
            .filter(|(id, path)| !id.is_empty() && !path.is_empty() && *path != "-")
        else {
            return Err(problem("CLI_USAGE", "leaner", "Expected --module ID=FILE."));
        };
        if let Some(target) = output {
            output_permissions(path, target).map_err(|e| problem("CLI_IO", target, e))?;
        }
        files.push((
            id,
            fs::read_to_string(path).map_err(|e| problem("CLI_IO", path, e))?,
        ));
    }
    let mut inputs = vec![(entry, source)];
    inputs.extend(files.iter().map(|(path, data)| (*path, data.as_str())));
    let compile = if heap {
        compile_javascript_heap_modules
    } else {
        compile_javascript_modules
    };
    Ok(compile(entry, &inputs, options)?.code)
}

fn run(args: Args) -> Result<(), Vec<Diagnostic>> {
    if args.check && args.output.as_deref() == Some("-") {
        return Err(problem(
            "CLI_USAGE",
            "leaner",
            "--check cannot compare against stdout. See leaner --help.",
        ));
    }
    let stdin = args.input == "-";
    let javascript = args.certify
        || args.script
        || args.heap
        || !args.module.is_empty()
        || args.javascript
        || args.input.ends_with(".js")
        || args.input.ends_with(".mjs");
    let file_name = match (stdin, javascript) {
        (true, true) => "stdin.js",
        (true, false) => "stdin.ts",
        _ => &args.input,
    };
    let source = if stdin {
        io::read_to_string(io::stdin().lock())
    } else {
        fs::read_to_string(&args.input)
    }
    .map_err(|e| problem("CLI_IO", file_name, e))?;

    let output = args.output.as_deref().filter(|path| *path != "-");
    let permissions = match output {
        Some(path) => {
            output_permissions(&args.input, path).map_err(|e| problem("CLI_IO", path, e))?
        }
        None => None,
    };
    let options = CompileOptions {
        file_name: file_name.into(),
        namespace: args.namespace,
        numbers: args.numbers,
    };
    let code = if args.script {
        compile_javascript_script(&source, &options)
    } else if !args.module.is_empty() {
        link(&args.module, &source, &options, output, args.heap)
    } else if args.heap && args.certify {
        javascript_heap_certificate(&source, &options)
    } else if args.heap {
        compile_javascript_heap(&source, &options)
    } else if args.certify {
        javascript_certificate(&source, &options)
    } else if javascript {
        compile_javascript(&source, &options)
    } else {
        compile(&source, &options)
    }?;
    if args.verify || args.certify {
        let file = output.unwrap_or("<generated.lean>");
        verify::check(&code).map_err(|e| lean_error(file, e))?;
    }

    match output {
        Some(path) if args.check => {
            if permissions.is_none() {
                return Err(problem("CLI_STALE", path, "Generated file is missing."));
            }
            let existing = fs::read(path).map_err(|e| problem("CLI_IO", path, e))?;
            if existing != code.as_bytes() {
                return Err(problem("CLI_STALE", path, "Generated file is out of date."));
            }
        }
        Some(path) => write_atomic(Path::new(path), &code, permissions)
            .map_err(|e| problem("CLI_IO", path, e))?,
        None if !args.check => io::stdout()
            .lock()
            .write_all(code.as_bytes())
            .map_err(|e| problem("CLI_IO", "<stdout>", e))?,
        None => (),
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = match Args::try_parse() {
        Ok(args) => args,
        Err(e) if e.kind() == ErrorKind::DisplayVersion => {
            println!("{}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        Err(e) if e.kind() == ErrorKind::DisplayHelp => e.exit(),
        Err(e) => {
            let json = env::args_os()
                .take_while(|s| s != "--")
                .any(|s| s == "--json");
            return report(&problem("CLI_USAGE", "leaner", e.to_string().trim()), json);
        }
    };
    let json = args.json;
    let result = match args.project {
        Some(op) => project_cli::run(&args, op),
        None => run(args).map(|()| ExitCode::SUCCESS),
    };
    match result {
        Ok(code) => code,
        Err(diagnostics) => report(&diagnostics, json),
    }
}
