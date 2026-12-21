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
    "Source/Operators",
    "Source/Local",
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
    let deadline = Instant::now() + Duration::from_secs(60);
    let executable = env::var_os("LEAN")
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "lean".into());
    let mut lean = Command::new(&executable);
    let dir;
    let local = code.starts_with("import Leaner.Source.Local");
    if local || code.starts_with("import Leaner.Runtime.Number\n") {
        // Give every invocation a private search path, independent of previously built oleans.
        dir = tempfile::Builder::new()
            .prefix("leaner-verify-")
            .tempdir()?;
        let target = dir.path().join("Leaner");
        let extra = if local { LOCAL } else { &[] };
        for (module, text) in RUNTIME.iter().chain(extra) {
            let source = target.join(format!("{module}.lean"));
            fs::create_dir_all(source.parent().unwrap())?;
            fs::write(&source, text)?;
            let mut build = Command::new(&executable);
            build
                .env("LEAN_PATH", dir.path())
                .arg("-R")
                .arg(dir.path())
                .arg("-o")
                .arg(source.with_extension("olean"))
                .arg(source)
                .stdin(Stdio::null());
            invoke(build, deadline)?;
        }
        lean.env("LEAN_PATH", dir.path());
    }
    // Temporary streams keep the timeout effective even if the child stops reading
    // stdin or emits more diagnostics than fit in an OS pipe.
    let mut input = tempfile::tempfile()?;
    input.write_all(code.as_bytes())?;
    input.rewind()?;
    lean.arg("--stdin").stdin(input);
    invoke(lean, deadline)
}

fn invoke(mut command: Command, deadline: Instant) -> Result<(), Error> {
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
            return Err(
                io::Error::new(io::ErrorKind::TimedOut, "Lean exceeded 60 seconds.").into(),
            );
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
