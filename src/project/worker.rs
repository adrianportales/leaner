//! Run only the embedded project adapter, never a script from the input tree.
use crate::evidence::codec::hash;
use std::fs::{self, File};
use std::io::{self, Read};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const FILES: &[(&str, &[u8])] = &[
    ("decode.mjs", include_bytes!("decode.mjs")),
    ("emit.mjs", include_bytes!("emit.mjs")),
    ("facts.mjs", include_bytes!("facts.mjs")),
    ("host.mjs", include_bytes!("host.mjs")),
    ("outputs.mjs", include_bytes!("outputs.mjs")),
    ("protocol.mjs", include_bytes!("protocol.mjs")),
    ("worker.mjs", include_bytes!("worker.mjs")),
];

pub(super) fn identity() -> String {
    let mut names = String::new();
    for (name, source) in FILES {
        names.push_str(&format!("{name}\n{}\n", hash(source)));
    }
    hash(names.as_bytes())
}

pub(super) fn run(
    node: &Path,
    package: &Path,
    action: &str,
    input: &[u8],
    limit: u64,
) -> io::Result<Vec<u8>> {
    // Temporary files avoid blocking on a pipe when the worker exits
    // before consuming stdin or produces a large error reply.
    let dir = tempfile::tempdir()?;
    let cwd = dir.path();
    for (name, source) in FILES {
        fs::write(cwd.join(name), source)?;
    }
    let mut command = Command::new(node);
    command
        .args(["--max-old-space-size=512", "worker.mjs", action])
        .arg(package);
    execute(command, cwd, input, limit)
}

pub(super) fn execute(
    mut command: Command,
    cwd: &Path,
    input: &[u8],
    limit: u64,
) -> io::Result<Vec<u8>> {
    let request = cwd.join("request");
    let reply = cwd.join("reply");
    let error = cwd.join("error");
    fs::write(&request, input)?;
    command.env_clear();
    // Node's Windows crypto initialization needs the system directory.
    #[cfg(windows)]
    if let Some(system_root) = std::env::var_os("SystemRoot") {
        command.env("SystemRoot", system_root);
    }
    let mut child = command
        .current_dir(cwd)
        .stdin(File::open(request)?)
        .stdout(Stdio::from(File::create(&reply)?))
        .stderr(Stdio::from(File::create(&error)?))
        .spawn()?;
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if start.elapsed() < Duration::from_secs(60) => {
                std::thread::sleep(Duration::from_millis(20));
            }
            result => {
                let _ = child.kill();
                let _ = child.wait();
                result?;
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "project compiler timeout",
                ));
            }
        }
    };
    if !status.success() {
        let mut message = Vec::new();
        File::open(error)?.take(4096).read_to_end(&mut message)?;
        return Err(io::Error::other(format!(
            "project compiler failed ({status}): {}",
            String::from_utf8_lossy(&message)
        )));
    }
    if fs::metadata(&reply)?.len() > limit || fs::metadata(error)?.len() != 0 {
        return Err(io::Error::other(
            "oversized or unexpected project compiler output",
        ));
    }
    fs::read(reply)
}
