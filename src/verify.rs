//! Verify freshly generated code against the exact runtime bundled into this build.
use std::env;
use std::fs::{self, File};
use std::io::{self, Read, Seek, Write};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use leaner::runtime_dependencies;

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
    run(code, budget(code)).map(drop)
}

pub const TOOLCHAIN: &str = include_str!("../lean-toolchain");
pub const REVISION: &str = "6caaee842e9495688c1567e78c0e68dbb96942aa";

pub struct ProjectCheck {
    pub code: String,
    pub timeout: u64,
}

// Check the identity reported by the Lean process elaborating the actual
// file. For certification also require the successful theorem audit marker.
pub fn project(code: &str, theorem: Option<&str>) -> Result<ProjectCheck, Error> {
    let code = format!(
        "{code}\n#eval IO.println s!\"LeanerToolchain {{Lean.versionString}} {{Lean.githash}}\"\n"
    );
    // Both project operations rebuild the complete linked runtime, which
    // can approach the single-file deadline under parallel test loads.
    let timeout = budget(&code).max(Duration::from_secs(360));
    let mut output = run(&code, timeout)?;
    if output.metadata()?.len() > 1 << 20 {
        return Err(io::Error::other("Lean project report exceeds 1 MiB.").into());
    }
    output.rewind()?;
    let mut log = String::new();
    output.read_to_string(&mut log)?;
    receipt(&log, theorem)?;
    Ok(ProjectCheck {
        code,
        timeout: timeout.as_secs(),
    })
}

fn receipt(log: &str, theorem: Option<&str>) -> io::Result<()> {
    let version = TOOLCHAIN
        .trim()
        .strip_prefix("leanprover/lean4:v")
        .expect("pinned Lean toolchain");
    let mut lines = log.lines().rev();
    if lines.next() != Some(format!("LeanerToolchain {version} {REVISION}").as_str()) {
        return Err(io::Error::other(
            "Missing or unexpected Lean version or revision.",
        ));
    }
    if let Some(name) = theorem
        && lines.next() != Some(format!("Checked {name}").as_str())
    {
        return Err(io::Error::other("Missing Lean theorem audit receipt."));
    }
    Ok(())
}

fn budget(code: &str) -> Duration {
    let local = code.starts_with("import Leaner.Source.Local");
    let heap = code.starts_with("import Leaner.Source.Heap\n");
    // Exact-byte certificates rebuild a larger independent source model.
    let certified = code.starts_with("import Leaner.Source.Local.");
    Duration::from_secs(if heap {
        480
    } else if certified {
        360
    } else if local {
        180
    } else {
        60
    })
}

fn run(code: &str, timeout: Duration) -> Result<File, Error> {
    let heap = code.starts_with("import Leaner.Source.Heap\n");
    let local = code.starts_with("import Leaner.Source.Local");
    let deadline = Instant::now() + timeout;
    let executable = env::var_os("LEAN")
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "lean".into());
    let mut lean = Command::new(&executable);
    let dir = tempfile::Builder::new()
        .prefix("leaner-verify-")
        .tempdir()?;
    if heap || local || code.starts_with("import Leaner.Runtime.Number\n") {
        // Give every invocation a private search path, independent of previously built oleans.
        let target = dir.path().join("Leaner");
        for (module, text) in runtime_dependencies(code)? {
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
) -> Result<File, Error> {
    command.arg("-o").arg(output);
    let log = invoke(command, deadline, timeout)?;
    // A wrapper that silently exits successfully is not evidence of a
    // completed Lean run. The destination is fresh for every invocation.
    if !fs::metadata(output).is_ok_and(|f| f.is_file() && f.len() > 0) {
        return Err(io::Error::other("Lean produced no compiled module.").into());
    }
    Ok(log)
}

fn invoke(mut command: Command, deadline: Instant, timeout: Duration) -> Result<File, Error> {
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
        return Ok(stdout);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_receipts_bind_the_pinned_lean_revision_and_requested_theorem() {
        let marker = format!("LeanerToolchain 4.19.0 {REVISION}\n");
        let name = "Example.f_project_correct";
        let checked = format!("Checked {name}\n{marker}");
        assert!(receipt(&marker, None).is_ok());
        assert!(receipt(&checked.replace('\n', "\r\n"), Some(name)).is_ok());
        assert!(receipt(&marker, Some(name)).is_err());
        assert!(receipt(&checked, Some("Example.other")).is_err());
        assert!(receipt(&checked.replace(REVISION, "unknown"), Some(name)).is_err());
        assert!(receipt(&marker.replace("4.19.0", "4.19.1"), None).is_err());
        assert!(receipt("", None).is_err());
    }
}
