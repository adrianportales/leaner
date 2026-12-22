//! Parse the sealed writes with the same trusted Node as W06. Load exactly
//! the reviewed Acorn bytes, bypassing package entry points and user hooks.
use super::worker;
use crate::ast::Syntax;
use crate::evidence::codec::hash;
use crate::{MAX_DEPTH, Rejection, check};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;
use tempfile::TempDir;

pub(super) const ACORN: &str = "fdb08546776ec6228b03e8d02b40d4ab3255bae5f401adba7ff5dad927ac5c9c";

pub(super) struct Parser<'a> {
    node: &'a Path,
    dir: TempDir,
}

impl<'a> Parser<'a> {
    pub fn new(node: &'a Path) -> io::Result<Self> {
        let package = std::env::var_os("LEANER_ACORN")
            .map(PathBuf::from)
            .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("node_modules/acorn"));
        Self::from_package(node, &package)
    }

    fn from_package(node: &'a Path, package: &Path) -> io::Result<Self> {
        if !package.is_absolute() {
            return Err(io::Error::other(
                "Expected an absolute Acorn installation path.",
            ));
        }
        let bytes = fs::read(package.join("dist/acorn.js"))?;
        if hash(&bytes) != ACORN {
            return Err(io::Error::other("Acorn 8.15.0 digest mismatch."));
        }
        let dir = tempfile::tempdir()?;
        fs::write(dir.path().join("acorn.cjs"), bytes)?;
        Ok(Self { node, dir })
    }

    pub fn parse(&self, source: &str) -> Result<Vec<Syntax>, Vec<Rejection>> {
        let cwd = self.dir.path();
        let mut command = Command::new(self.node);
        command
            .args([
                "--max-old-space-size=512",
                "--input-type=commonjs",
                "-e",
                check::JAVASCRIPT_ADAPTER,
            ])
            .arg(cwd.join("acorn.cjs"))
            .arg(MAX_DEPTH.to_string())
            .arg("heap-module");
        worker::execute(command, cwd, source.as_bytes(), 32 << 20)
            .and_then(|bytes| check::javascript_reply(&bytes))
            .map_err(|e| vec![Rejection::at_start("CLI_ACORN", e.to_string())])?
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn incomplete_or_inconsistent_parser_replies_are_tool_errors() {
        for bad in [
            "{}",
            r#"{"nodes":[]}"#,
            r#"{"nodes":[{"kind":"Identifier"}]}"#,
            r#"{"nodes":[{"kind":"Program"}]}"#,
            r#"{"nodes":[{"kind":"Program","children":{"body":[1]}}]}"#,
            r#"{"nodes":[{"kind":"Program","children":{"body":[0]}}]}"#,
            r#"{"nodes":[{"kind":"Program","children":{"body":[]}},{"kind":"Identifier"}]}"#,
            r#"{"nodes":[{"kind":"Program","children":{"body":[1,1]}},{"kind":"EmptyStatement","depth":1}]}"#,
        ] {
            assert!(check::javascript_reply(bad.as_bytes()).is_err(), "{bad}");
        }
        assert!(
            check::javascript_reply(br#"{"overflow":true}"#)
                .unwrap()
                .is_err()
        );
    }

    #[test]
    fn reject_changed_parser_bytes_before_launch() {
        let root = tempfile::tempdir().unwrap();
        fs::create_dir(root.path().join("dist")).unwrap();
        fs::write(
            root.path().join("dist/acorn.js"),
            b"exports.version = '8.15.0';",
        )
        .unwrap();
        assert!(
            matches!(Parser::from_package(Path::new("node"), root.path()), Err(e) if e.to_string().contains("digest mismatch"))
        );
    }
}
