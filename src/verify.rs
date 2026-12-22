//! Verify freshly generated code against the exact runtime bundled into this build.
use std::env;
use std::fs;
use std::io::{self, Read, Seek, Write};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

// Each verifier process gets a private module root.
macro_rules! modules {
    ($($name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!("../Leaner/", $name, ".lean")))),*]
    };
}

type Module = (&'static str, &'static str);

const BUNDLED: &[Module] = modules![
    "Runtime/Arithmetic",
    "Runtime/Binary64",
    "Runtime/Bitwise",
    "Runtime/Number",
    "Source",
    "Source/ArrayOps",
    "Source/BigInt",
    "Source/BigInt/Check",
    "Source/BigInt/Proofs",
    "Source/Casing",
    "Source/Check",
    "Source/Collection",
    "Source/Date",
    "Source/Decimal",
    "Source/Dense",
    "Source/Elementary",
    "Source/Env",
    "Source/Eval",
    "Source/Heap",
    "Source/Heap/Action",
    "Source/Heap/Arguments",
    "Source/Heap/ArrayFromAsync",
    "Source/Heap/Arrays",
    "Source/Heap/AsyncGenerators",
    "Source/Heap/AsyncGenerators/Core",
    "Source/Heap/AsyncIterators",
    "Source/Heap/AsyncTasks",
    "Source/Heap/AsyncTasks/Core",
    "Source/Heap/Atomics",
    "Source/Heap/Base",
    "Source/Heap/Binary",
    "Source/Heap/Binary/Base",
    "Source/Heap/Binary/Buffer",
    "Source/Heap/Binary/Codecs",
    "Source/Heap/Binary/Methods",
    "Source/Heap/Binary/Typed",
    "Source/Heap/Bytes",
    "Source/Heap/Cells",
    "Source/Heap/Certified",
    "Source/Heap/Certified/Arithmetic",
    "Source/Heap/Certified/Branches",
    "Source/Heap/Certified/Control",
    "Source/Heap/Certified/Expressions",
    "Source/Heap/Certified/Source",
    "Source/Heap/Certified/Split",
    "Source/Heap/Classes",
    "Source/Heap/Code",
    "Source/Heap/Collection",
    "Source/Heap/Convert",
    "Source/Heap/Dates",
    "Source/Heap/Dates/Locale",
    "Source/Heap/Dates/LocaleFormat",
    "Source/Heap/Disposal",
    "Source/Heap/Elements",
    "Source/Heap/Environments",
    "Source/Heap/Evaluation",
    "Source/Heap/Functions",
    "Source/Heap/Generators",
    "Source/Heap/Instructions",
    "Source/Heap/Iterator",
    "Source/Heap/IteratorHelpers",
    "Source/Heap/Json",
    "Source/Heap/JsonObjects",
    "Source/Heap/Machine",
    "Source/Heap/Maps",
    "Source/Heap/Modules",
    "Source/Heap/Object",
    "Source/Heap/Objects",
    "Source/Heap/Primitive",
    "Source/Heap/Promises",
    "Source/Heap/Promises/Core",
    "Source/Heap/Proof",
    "Source/Heap/Properties",
    "Source/Heap/Proxies",
    "Source/Heap/Realm",
    "Source/Heap/RegexObjects",
    "Source/Heap/RegexObjects/Text",
    "Source/Heap/Regexp",
    "Source/Heap/Regexp/Exec",
    "Source/Heap/Regexp/Model",
    "Source/Heap/Regexp/Parser",
    "Source/Heap/Regexp/Unicode",
    "Source/Heap/Regexp/UnicodeData",
    "Source/Heap/Scalar",
    "Source/Heap/Steps",
    "Source/Heap/Strings",
    "Source/Heap/SumPrecise",
    "Source/Heap/WeakRefs",
    "Source/Heap/World",
    "Source/Json",
    "Source/Keyed",
    "Source/Local",
    "Source/Local/Arithmetic",
    "Source/Local/Binding",
    "Source/Local/BooleanExpr",
    "Source/Local/Branch",
    "Source/Local/Calls",
    "Source/Local/Certified",
    "Source/Local/Compatibility",
    "Source/Local/Compose",
    "Source/Local/Conditional",
    "Source/Local/Equality",
    "Source/Local/Fold",
    "Source/Local/Formula",
    "Source/Local/Infix",
    "Source/Local/Named",
    "Source/Local/Predicate",
    "Source/Local/Proofs",
    "Source/Local/Unary",
    "Source/Local/While",
    "Source/Machine",
    "Source/Math",
    "Source/Normalize",
    "Source/NumberText",
    "Source/Operators",
    "Source/ParsePrefix",
    "Source/Power",
    "Source/Precision",
    "Source/Radix",
    "Source/Regexp",
    "Source/StringNumeric",
    "Source/StringOps",
    "Source/Syntax",
    "Source/Trig",
    "Source/TypedArray",
    "Source/Uri",
    "Source/Value",
    "Source/Vector",
    "Theorems/Number",
];

// The generator and bundled sources use one import per line. Follow those
// imports directly so a second certificate cannot lose a dependency. Only
// catalog entries supply paths or text to the filesystem.
fn dependencies(code: &str) -> io::Result<Vec<Module>> {
    fn visit(code: &str, out: &mut Vec<Module>, stack: &mut Vec<&str>) -> io::Result<()> {
        for name in code.lines().map_while(|s| s.strip_prefix("import ")) {
            let Some(module) = name.strip_prefix("Leaner.") else {
                continue;
            };
            let path = module.replace('.', "/");
            let &(id, text) = BUNDLED
                .iter()
                .find(|(id, _)| *id == path)
                .ok_or_else(|| io::Error::other(format!("Missing bundled module {name}.")))?;
            if out.iter().any(|(built, _)| *built == id) {
                continue;
            }
            if stack.contains(&id) {
                return Err(io::Error::other(format!("Cyclic bundled import {name}.")));
            }
            stack.push(id);
            visit(text, out, stack)?;
            stack.pop();
            out.push((id, text));
        }
        Ok(())
    }
    let mut out = Vec::new();
    visit(code, &mut out, &mut Vec::new())?;
    Ok(out)
}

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
    let heap = code.starts_with("import Leaner.Source.Heap\n");
    // Exact-byte certificates rebuild a larger independent source model.
    let certified = code.starts_with("import Leaner.Source.Local.");
    let timeout = Duration::from_secs(if heap {
        480
    } else if certified {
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
    if heap || local || code.starts_with("import Leaner.Runtime.Number\n") {
        // Give every invocation a private search path, independent of previously built oleans.
        let target = dir.path().join("Leaner");
        for (module, text) in dependencies(code)? {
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_module_graph_covers_every_import_once_before_use() {
        let mut names = std::collections::BTreeSet::new();
        for (id, text) in BUNDLED {
            assert!(names.insert(id));
            let imports = dependencies(text).unwrap();
            for import in text
                .lines()
                .filter_map(|s| s.strip_prefix("import Leaner."))
            {
                let path = import.replace('.', "/");
                assert!(
                    imports.iter().any(|(dep, _)| *dep == path),
                    "{id} -> {import}"
                );
            }
        }
        let order = dependencies(
            "import Leaner.Source.Local.Named\nimport Leaner.Source.Local.Conditional\n",
        )
        .unwrap();
        let index = |name| order.iter().position(|(id, _)| *id == name).unwrap();
        assert!(index("Source/Local/Infix") < index("Source/Local/Named"));
        assert!(index("Source/Local/Equality") < index("Source/Local/Conditional"));
        assert_eq!(
            order.iter().filter(|(id, _)| *id == "Source/Local").count(),
            1
        );
        assert!(!order.iter().any(|(id, _)| *id == "Source/Local/While"));
        let heap = dependencies("import Leaner.Source.Heap\n").unwrap();
        assert_eq!(heap.last().unwrap().0, "Source/Heap");
        assert!(heap.iter().any(|(id, _)| *id == "Source/Heap/Machine"));
        assert!(!heap.iter().any(|(id, _)| *id == "Source/Local"));
        let certified =
            dependencies("import Leaner.Source.Heap\nimport Leaner.Source.Heap.Certified\n")
                .unwrap();
        assert_eq!(certified.last().unwrap().0, "Source/Heap/Certified");
        assert!(
            certified
                .iter()
                .any(|(id, _)| *id == "Source/Heap/Certified/Source")
        );
        assert_eq!(
            certified
                .iter()
                .filter(|(id, _)| *id == "Source/Heap")
                .count(),
            1
        );
        assert!(dependencies("import Leaner.OutOfTree").is_err());
    }
}
