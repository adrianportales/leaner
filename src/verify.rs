//! Verify freshly generated code against the exact runtime bundled into this build.
use std::env;
use std::fs;
use std::io::{self, Read, Seek, Write};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

// Dependency order matters. Each verifier process gets a private module root.
macro_rules! modules {
    ($($name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!("../Leaner/", $name, ".lean")))),*]
    };
}

const RUNTIME: &[(&str, &str)] = modules![
    "Runtime/Binary64",
    "Runtime/Arithmetic",
    "Runtime/Bitwise",
    "Runtime/Number",
];
const LOCAL: &[(&str, &str)] = modules![
    "Source/Machine",
    "Source/Value",
    "Source/Env",
    "Source/Math",
    "Source/Precision",
    "Source/Power",
    "Source/Elementary",
    "Source/Trig",
    "Source/NumberText",
    "Source/StringNumeric",
    "Source/Operators",
    "Source/Decimal",
    "Source/Radix",
    "Source/Uri",
    "Source/ArrayOps",
    "Source/Dense",
    "Source/Vector",
    "Source/Json",
    "Source/Regexp",
    "Source/TypedArray",
    "Source/Casing",
    "Source/Normalize",
    "Source/StringOps",
    "Source/ParsePrefix",
    "Source/Local",
];

const CERTIFIED: &[(&str, &str)] = modules![
    "Source/Syntax",
    "Source/Check",
    "Source/Eval",
    "Source/BigInt",
    "Source/BigInt/Proofs",
    "Source/BigInt/Check",
    "Source/Local/Proofs",
    "Source/Local/Compatibility",
    "Source",
];
const EXACT: &[(&str, &str)] = modules!["Source/Local/Certified"];
const BOOLEAN: &[(&str, &str)] = modules!["Source/Local/BooleanExpr"];
const BINDING: &[(&str, &str)] = modules!["Source/Local/Binding"];
const EQUALITY: &[(&str, &str)] = modules!["Source/Local/Equality"];
const UNARY: &[(&str, &str)] = modules!["Source/Local/Unary"];
const BRANCH: &[(&str, &str)] = modules!["Source/Local/Branch"];
const COMPOSE: &[(&str, &str)] = modules!["Source/Local/Compose"];
const ARITHMETIC: &[(&str, &str)] = modules!["Theorems/Number", "Source/Local/Arithmetic"];
const WHILE: &[(&str, &str)] = modules!["Source/Local/Calls", "Source/Local/While"];
// Each checker in this list uses the ones above it.
const FORMULAS: &[(&str, &str)] = modules![
    "Source/Local/Formula",
    "Source/Local/Infix",
    "Source/Local/Predicate",
    "Source/Local/Named",
];

pub enum Error {
    Environment(io::Error),
    Rejected(String),
}

impl From<io::Error> for Error {
    fn from(error: io::Error) -> Self {
        Self::Environment(error)
    }
}

pub fn check(code: &str) -> Result<(), Error> {
    let local = code.starts_with("import Leaner.Source.Local");
    // Exact-byte certificates rebuild a larger independent source model.
    let certified = code.starts_with("import Leaner.Source.Local.");
    let timeout = Duration::from_secs(if certified {
        360
    } else if local {
        180
    } else {
        60
    });
    let deadline = Instant::now() + timeout;
    let executable = env::var_os("LEAN")
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "lean".into());
    let mut lean = Command::new(&executable);
    let dir = tempfile::Builder::new()
        .prefix("leaner-verify-")
        .tempdir()?;
    if local || code.starts_with("import Leaner.Runtime.Number\n") {
        // Give every invocation a private search path, independent of previously built oleans.
        let target = dir.path().join("Leaner");
        let extra = if local { LOCAL } else { &[] };
        let proofs = if certified { CERTIFIED } else { &[] };
        let empty = &FORMULAS[..0];
        let arithmetic = if code.lines().nth(1) == Some("import Leaner.Source.Local.Arithmetic") {
            ARITHMETIC
        } else {
            empty
        };
        let (checker, extension) = match code.lines().next() {
            Some("import Leaner.Source.Local.Certified") => (EXACT, empty),
            Some("import Leaner.Source.Local.Formula") => (&FORMULAS[..1], empty),
            Some("import Leaner.Source.Local.Infix") => (&FORMULAS[..2], arithmetic),
            Some("import Leaner.Source.Local.Arithmetic") => (&FORMULAS[..2], ARITHMETIC),
            Some("import Leaner.Source.Local.While") => (&FORMULAS[..2], WHILE),
            Some("import Leaner.Source.Local.BooleanExpr") => (&FORMULAS[..2], BOOLEAN),
            Some("import Leaner.Source.Local.Binding") => (&FORMULAS[..2], BINDING),
            Some("import Leaner.Source.Local.Equality") => (&FORMULAS[..2], EQUALITY),
            Some("import Leaner.Source.Local.Unary") => (&FORMULAS[..2], UNARY),
            Some("import Leaner.Source.Local.Branch") => (FORMULAS, BRANCH),
            Some("import Leaner.Source.Local.Compose") => (FORMULAS, COMPOSE),
            Some("import Leaner.Source.Local.Predicate") => (&FORMULAS[..3], empty),
            Some("import Leaner.Source.Local.Named") => (FORMULAS, arithmetic),
            _ => (empty, empty),
        };
        for (module, text) in RUNTIME
            .iter()
            .chain(extra)
            .chain(proofs)
            .chain(checker)
            .chain(extension)
        {
            let source = target.join(format!("{module}.lean"));
            fs::create_dir_all(source.parent().unwrap())?;
            fs::write(&source, text)?;
            let mut build = Command::new(&executable);
            build
                .env("LEAN_PATH", dir.path())
                .arg("-R")
                .arg(dir.path())
                .arg(&source)
                .stdin(Stdio::null());
            check_module(build, &source.with_extension("olean"), deadline, timeout)?;
        }
        lean.env("LEAN_PATH", dir.path());
    }
    // Temporary streams keep the timeout effective even if the child stops reading
    // stdin or emits more diagnostics than fit in an OS pipe.
    let mut input = tempfile::tempfile()?;
    input.write_all(code.as_bytes())?;
    input.rewind()?;
    lean.arg("--stdin").stdin(input);
    check_module(lean, &dir.path().join("Generated.olean"), deadline, timeout)
}

fn check_module(
    mut command: Command,
    output: &std::path::Path,
    deadline: Instant,
    timeout: Duration,
) -> Result<(), Error> {
    command.arg("-o").arg(output);
    invoke(command, deadline, timeout)?;
    // A wrapper that silently exits successfully is not evidence of a
    // completed Lean run. The destination is fresh for every invocation.
    if !fs::metadata(output).is_ok_and(|f| f.is_file() && f.len() > 0) {
        return Err(io::Error::other("Lean produced no compiled module.").into());
    }
    Ok(())
}

fn invoke(mut command: Command, deadline: Instant, timeout: Duration) -> Result<(), Error> {
    let stdout = tempfile::tempfile()?;
    let stderr = tempfile::tempfile()?;
    command
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?);
    let mut child = command.spawn().map_err(|e| {
        io::Error::new(
            e.kind(),
            format!("{}: {e}", command.get_program().to_string_lossy()),
        )
    })?;
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            return Err(io::Error::new(
                io::ErrorKind::TimedOut,
                format!("Lean exceeded {} seconds.", timeout.as_secs()),
            )
            .into());
        }
        thread::sleep(Duration::from_millis(10));
    };
    if status.success() {
        return Ok(());
    }
    let Some(status) = status.code() else {
        return Err(io::Error::other(format!("Lean terminated by {status}")).into());
    };
    let mut details = Vec::new();
    for mut file in [stdout, stderr] {
        file.rewind()?;
        let mut bytes = Vec::new();
        file.take(1024 * 1024).read_to_end(&mut bytes)?;
        let text = String::from_utf8_lossy(&bytes);
        if !text.trim().is_empty() {
            details.push(text.trim().to_owned());
        }
    }
    if details.is_empty() {
        details.push(format!("Lean exited with status {status}."));
    }
    Err(Error::Rejected(details.join("\n")))
}
