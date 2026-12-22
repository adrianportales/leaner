//! Run the pinned syntax adapters with source on stdin.
use crate::ast::Syntax;
use crate::{MAX_DEPTH, Rejection};
use serde::Deserialize;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

#[derive(Default, Deserialize)]
#[serde(default)]
struct Analysis {
    comments: Vec<(usize, String)>,
    references: bool,
    errors: Vec<Rejection>,
    overflow: bool,
    nodes: Vec<Syntax>,
}

fn analyze(
    source: &str,
    adapter: &str,
    package_var: &str,
    dependency: &str,
    goal: &str,
) -> io::Result<Analysis> {
    // Resolve the dependency against the compiler installation, never a user's
    // input directory. The adapter is constant, even for untrusted source.
    let package = std::env::var_os(package_var)
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("node_modules")
                .join(dependency)
        });
    if !package.is_absolute() || !package.is_dir() {
        return Err(io::Error::other(format!(
            "Expected a {} package directory at {}.",
            if dependency == "typescript" {
                "TypeScript"
            } else {
                "Acorn"
            },
            package.display()
        )));
    }
    let mut child = Command::new("node")
        .args(["--input-type=commonjs", "-e", adapter])
        .arg(package)
        .arg(MAX_DEPTH.to_string())
        .arg(goal)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    // The checker consumes the entire source before it writes any output.
    let write = child.stdin.take().unwrap().write_all(source.as_bytes());
    let output = child.wait_with_output()?;
    if !output.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&output.stderr).trim().to_owned(),
        ));
    }
    write?;
    Ok(serde_json::from_slice(&output.stdout)?)
}

// ECMAScript counts the byte-order mark as whitespace and excludes NEXT LINE.
fn trim_js(text: &str) -> &str {
    text.trim_start_matches(|c: char| c == '\u{feff}' || (c != '\u{85}' && c.is_whitespace()))
}

fn suppression(text: &str) -> bool {
    let text = trim_js(text);
    ["@ts-ignore", "@ts-nocheck", "@ts-expect-error"]
        .iter()
        .any(|s| {
            text.get(..s.len())
                .is_some_and(|part| part.eq_ignore_ascii_case(s))
        })
}

// TypeScript recognizes a directive prefix on the final line of a block
// comment. Only scanner comment tokens count, never text in string literals.
fn directive((offset, text): &(usize, String)) -> Option<usize> {
    if let Some(body) = text.strip_prefix("//") {
        let triple = body.strip_prefix('/');
        let reference = triple.is_some_and(|s| {
            let s = trim_js(s);
            s.get(..10)
                .is_some_and(|prefix| prefix.eq_ignore_ascii_case("<reference"))
                && !s
                    .as_bytes()
                    .get(10)
                    .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        });
        return (reference || suppression(triple.unwrap_or(body))).then_some(*offset);
    }
    let line = text.rsplit(['\n', '\r', '\u{2028}', '\u{2029}']).next()?;
    let body = trim_js(line).trim_start_matches(['/', '*']);
    suppression(body).then(|| offset + text[..text.len() - line.len()].encode_utf16().count())
}

pub(crate) fn check(source: &str) -> Result<Vec<Syntax>, Vec<Rejection>> {
    let analysis = analyze(source, include_str!("typescript.cjs"), "LEANER_TYPESCRIPT", "typescript", "module").map_err(|e| vec![Rejection::at_start(
        "CLI_TYPESCRIPT",
        format!("Could not run the TypeScript checker. Install Node.js and run npm ci in the Leaner checkout. {e}"),
    )])?;
    let offset = analysis.comments.iter().find_map(directive);
    if analysis.references || offset.is_some() {
        return Err(vec![Rejection {
            code: "L101".into(),
            message:
                "TypeScript diagnostic suppressions and external references are not supported."
                    .into(),
            offset: offset.unwrap_or_default(),
        }]);
    }
    checked_tree(analysis)
}

pub(crate) const JAVASCRIPT_ADAPTER: &str = concat!(
    include_str!("javascript/fragments.cjs"),
    "\n",
    include_str!("javascript.cjs")
);

pub(crate) fn javascript_reply(bytes: &[u8]) -> io::Result<Result<Vec<Syntax>, Vec<Rejection>>> {
    checked_javascript(serde_json::from_slice(bytes)?)
}

fn checked_javascript(analysis: Analysis) -> io::Result<Result<Vec<Syntax>, Vec<Rejection>>> {
    let result = checked_tree(analysis);
    if let Ok(nodes) = &result
        && !crate::ast::module_tree(nodes)
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Invalid JavaScript parser tree.",
        ));
    }
    Ok(result)
}

pub(crate) fn javascript_goal(
    source: &str,
    script: bool,
    heap: bool,
) -> Result<Vec<Syntax>, Vec<Rejection>> {
    let goal = match (script, heap) {
        (true, _) => "heap-script",
        (false, true) => "heap-module",
        (false, false) => "module",
    };
    analyze(source, JAVASCRIPT_ADAPTER, "LEANER_ACORN", "acorn", goal)
        .and_then(checked_javascript)
        .map_err(|e| {
            vec![Rejection::at_start(
                "CLI_ACORN",
                format!("Could not parse JavaScript. Install Node.js and run npm ci. {e}"),
            )]
        })?
}

fn checked_tree(analysis: Analysis) -> Result<Vec<Syntax>, Vec<Rejection>> {
    if !analysis.errors.is_empty() {
        return Err(analysis.errors);
    }
    if analysis.overflow || analysis.nodes.iter().any(|n| n.depth > MAX_DEPTH) {
        return Err(vec![Rejection::at_start(
            "L003",
            "Program nesting exceeds the compiler limit.",
        )]);
    }
    Ok(analysis.nodes)
}
