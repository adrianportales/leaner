//! W05 read-only acquisition. The caller supplies a stable root with trusted
//! ancestors. Identity and metadata checks detect ordinary concurrent changes,
//! not adversarial path substitution. No disk access occurs after capture.
use same_file::Handle;
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, Metadata};
use std::io::{self, Read};
use std::path::{Path, PathBuf};
use std::time::SystemTime;

const MAX_PATHS: usize = 256;
pub(super) const MAX_PATH_BYTES: usize = 240;
const MAX_FILE: u64 = 65_536;
const MAX_TOTAL: u64 = 1_048_576;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViewError {
    Policy,
    Missing,
    InvalidEncoding,
    Changed,
    Io(io::ErrorKind),
    Limit,
}

impl From<io::Error> for ViewError {
    fn from(error: io::Error) -> Self {
        match error.kind() {
            io::ErrorKind::PermissionDenied => Self::Policy,
            kind => Self::Io(kind),
        }
    }
}

impl std::fmt::Display for ViewError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Policy => "project access denied",
            Self::Missing => "required project file missing",
            Self::InvalidEncoding => "project file is not UTF-8",
            Self::Changed => "project changed during capture",
            Self::Io(kind) => return write!(f, "project input error: {kind}"),
            Self::Limit => "project capture limit exceeded",
        })
    }
}

impl std::error::Error for ViewError {}

/// Portable logical path grammar from the W05 wire contract.
pub fn valid_path(path: &str) -> bool {
    (1..=MAX_PATH_BYTES).contains(&path.len())
        && path.split('/').all(|part| {
            if part.is_empty()
                || part.ends_with('.')
                || !part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
            {
                return false;
            }
            let base = part.split('.').next().unwrap().to_ascii_uppercase();
            !matches!(base.as_str(), "CON" | "PRN" | "AUX" | "NUL")
                && !matches!(
                    base.as_bytes(),
                    [b'C', b'O', b'M', b'1'..=b'9'] | [b'L', b'P', b'T', b'1'..=b'9']
                )
        })
}

// Reject file/directory conflicts and differing spellings of a shared prefix,
// including when neither requested path yet exists.
fn conflicts(a: &str, b: &str) -> bool {
    for (x, y) in a.split('/').zip(b.split('/')) {
        if x != y {
            return x.eq_ignore_ascii_case(y);
        }
    }
    true
}

pub(super) fn linked(metadata: &Metadata) -> bool {
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        // FILE_ATTRIBUTE_REPARSE_POINT also covers junctions.
        metadata.file_attributes() & 0x400 != 0
    }
    #[cfg(not(windows))]
    metadata.is_symlink()
}

pub(super) fn check_file(file: &File) -> Result<Metadata, ViewError> {
    let metadata = file.metadata()?;
    #[cfg(windows)]
    let links = winapi_util::file::information(file)?.number_of_links();
    #[cfg(unix)]
    let links = std::os::unix::fs::MetadataExt::nlink(&metadata);
    #[cfg(not(any(windows, unix)))]
    let links = 0; // No validated link-count implementation for this host.
    if !metadata.is_file() || linked(&metadata) || links != 1 {
        return Err(ViewError::Policy);
    }
    Ok(metadata)
}

// Check every component before descent. A case mismatch or a second spelling
// on the host must not be confused with a negative lookup.
fn locate(
    root: &Path,
    path: &str,
    budget: &mut usize,
    absent: bool,
) -> Result<Option<PathBuf>, ViewError> {
    let mut current = root.to_path_buf();
    let mut parts = path.split('/').peekable();
    while let Some(part) = parts.next() {
        let mut exact = false;
        for entry in fs::read_dir(&current)? {
            *budget = budget.checked_sub(1).ok_or(ViewError::Limit)?;
            let name = entry?.file_name();
            if let Some(name) = name.to_str()
                && name.eq_ignore_ascii_case(part)
            {
                if name != part {
                    return Err(ViewError::Policy);
                }
                exact = true;
            }
        }
        current.push(part);
        let meta = match fs::symlink_metadata(&current) {
            Ok(meta) => meta,
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                return if exact {
                    Err(ViewError::Changed)
                } else {
                    Ok(None)
                };
            }
            Err(e) => return Err(e.into()),
        };
        // A nearer package can shadow a bound helper even without its own
        // metadata. Reject the entry itself without opening it or its children.
        if absent && parts.peek().is_none() && exact && !linked(&meta) {
            return Err(ViewError::Changed);
        }
        let valid_type = if parts.peek().is_some() {
            meta.is_dir()
        } else {
            meta.is_file()
        };
        if !exact || linked(&meta) || !valid_type {
            return Err(ViewError::Policy);
        }
    }
    if current.canonicalize()? != current {
        return Err(ViewError::Policy);
    }
    Ok(Some(current))
}

// Hold the opened identity until every positive and negative lookup has
// been rechecked, so a path replacement cannot reuse a released identifier.
struct Observation {
    handle: Handle,
    len: u64,
    modified: SystemTime,
}

impl Observation {
    fn acquire(
        path: &Path,
        remaining: &mut u64,
        file_limit: u64,
    ) -> Result<(Self, Vec<u8>), ViewError> {
        let handle = Handle::from_file(File::open(path)?)?;
        let meta = check_file(handle.as_file())?;
        let len = meta.len();
        if len > file_limit || len > *remaining {
            return Err(ViewError::Limit);
        }
        if handle != Handle::from_path(path)? {
            return Err(ViewError::Changed);
        }
        let modified = meta.modified()?;
        let mut bytes = Vec::with_capacity(len as usize);
        handle.as_file().take(len + 1).read_to_end(&mut bytes)?;
        if bytes.len() as u64 != len {
            return Err(ViewError::Changed);
        }
        std::str::from_utf8(&bytes).map_err(|_| ViewError::InvalidEncoding)?;
        *remaining -= len;
        Ok((
            Self {
                handle,
                len,
                modified,
            },
            bytes,
        ))
    }

    fn verify(&self, path: &Path) -> Result<(), ViewError> {
        if self.handle != Handle::from_path(path)? {
            return Err(ViewError::Changed);
        }
        let meta = check_file(self.handle.as_file())?;
        if self.len != meta.len() || self.modified != meta.modified()? {
            return Err(ViewError::Changed);
        }
        Ok(())
    }
}

pub struct FileView {
    files: BTreeMap<String, Option<Vec<u8>>>,
}

impl FileView {
    /// Each request list and their union admit 256 paths. Files are limited
    /// to 64 KiB each and 1 MiB in total. Only declared misses yield None.
    pub fn capture(root: &Path, required: &[&str], probes: &[&str]) -> Result<Self, ViewError> {
        Self::bounded(root, required, probes, &[], MAX_FILE, MAX_TOTAL)
    }

    // JS may expand beyond a source file's 64 KiB limit. Keep the W06
    // bound on *all* emitted bytes and the same path and alias policy.
    pub(super) fn deployed(
        root: &Path,
        paths: &[&str],
        absent: &[&str],
    ) -> Result<Self, ViewError> {
        const MAX_EMIT: u64 = 4 << 20;
        Self::bounded(root, &[], paths, absent, MAX_EMIT, MAX_EMIT)
    }

    fn bounded(
        root: &Path,
        required: &[&str],
        probes: &[&str],
        absent: &[&str],
        file_limit: u64,
        total_limit: u64,
    ) -> Result<Self, ViewError> {
        if required.len() > MAX_PATHS || probes.len() > MAX_PATHS || absent.len() > MAX_PATHS {
            return Err(ViewError::Limit);
        }
        let mut requested = BTreeSet::new();
        for &name in required.iter().chain(probes).chain(absent) {
            if !valid_path(name) {
                return Err(ViewError::Policy);
            }
            if !requested.contains(name) && requested.iter().any(|&prior| conflicts(prior, name)) {
                return Err(ViewError::Policy);
            }
            requested.insert(name);
            if requested.len() > MAX_PATHS {
                return Err(ViewError::Limit);
            }
        }

        // A trailing slash or "/." makes Unix lstat follow the final link.
        // Strip these lexically before checking the root itself.
        let root: PathBuf = root.components().collect();
        let meta = root.symlink_metadata()?;
        if linked(&meta) || !meta.is_dir() {
            return Err(ViewError::Policy);
        }
        let root = root.canonicalize()?;
        let mut files = BTreeMap::new();
        let mut observations = Vec::new();
        let mut remaining = total_limit;
        // Includes name checks during the final revalidation pass.
        let mut budget = 1_048_576;
        for name in requested {
            let (observation, bytes) =
                match locate(&root, name, &mut budget, absent.contains(&name))? {
                    Some(path) => {
                        let (record, bytes) =
                            Observation::acquire(&path, &mut remaining, file_limit)?;
                        (Some(record), Some(bytes))
                    }
                    None if required.contains(&name) => return Err(ViewError::Missing),
                    None => (None, None),
                };
            files.insert(name.to_owned(), bytes);
            observations.push((name, observation));
        }
        for (name, observation) in observations {
            match (
                observation,
                locate(&root, name, &mut budget, absent.contains(&name))?,
            ) {
                (Some(record), Some(path)) => record.verify(&path)?,
                (None, None) => {}
                _ => return Err(ViewError::Changed),
            }
        }
        Ok(Self { files })
    }

    pub fn read(&self, path: &str) -> Result<Option<&[u8]>, ViewError> {
        self.files
            .get(path)
            .map(Option::as_deref)
            .ok_or(ViewError::Policy)
    }

    /// Return sorted direct child names in the declared, present namespace.
    /// The empty string denotes the logical root.
    pub fn list(&self, directory: &str) -> Result<Vec<&str>, ViewError> {
        let mut children = BTreeSet::new();
        for (path, bytes) in &self.files {
            if bytes.is_none() {
                continue;
            }
            let child = if directory.is_empty() {
                path.as_str()
            } else if let Some(rest) = path
                .strip_prefix(directory)
                .and_then(|s| s.strip_prefix('/'))
            {
                rest
            } else {
                continue;
            };
            children.insert(child.split('/').next().unwrap());
        }
        if children.is_empty() && !directory.is_empty() {
            return Err(ViewError::Policy);
        }
        Ok(children.into_iter().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::tempdir;

    #[test]
    fn portable_paths_exclude_host_aliases() {
        for path in [
            "a",
            "a.b.c",
            ".env",
            "dir/_-3/x.ts",
            "com0",
            "lpt10.foo",
            &"a".repeat(240),
        ] {
            assert!(valid_path(path), "{path}");
        }
        for path in [
            "",
            ".",
            "..",
            "a.",
            "x./y",
            "./a",
            "a/../b",
            "/x",
            "x/",
            "a//b",
            "x\\y",
            "c:/file",
            "x:type",
            "a b",
            "x\0",
            "é",
            "con",
            "prn.X",
            "aux",
            "Nul.txt",
            "dir/Com1.ts",
            "lpt9.foo.bar",
            &"a".repeat(241),
        ] {
            assert!(!valid_path(path), "{path:?}");
        }
    }

    #[test]
    fn relocation_preserves_raw_bytes_and_seals_misses_and_directory_entries() {
        let mut views = Vec::new();
        let original = "\u{feff}export const s = '🚀';\r\n".as_bytes();
        for _ in 0..2 {
            let dir = tempdir().unwrap();
            let root = dir.path().join("réplique");
            fs::create_dir_all(root.join("src")).unwrap();
            fs::create_dir_all(dir.path().join("node_modules/@types/pkg")).unwrap();
            fs::write(
                dir.path().join("node_modules/@types/pkg/index.d.ts"),
                "ambient",
            )
            .unwrap();
            fs::write(root.join("src/main.ts"), original).unwrap();
            fs::write(root.join("src/private.ts"), "hidden").unwrap();
            fs::write(root.join("package-lock.json"), b"{}").unwrap();

            let capture = || {
                FileView::capture(
                    &root,
                    &["src/main.ts", "package-lock.json"],
                    &["src/main.ts", "src/new.ts", "node_modules/pkg/index.ts"],
                )
                .unwrap()
            };
            let before = capture();
            fs::write(root.join("src/new.ts"), []).unwrap();
            fs::write(root.join("src/main.ts"), b"changed").unwrap();
            let after = capture();
            assert_eq!(
                after.read("src/main.ts").unwrap(),
                Some(b"changed".as_slice())
            );
            assert_eq!(after.read("src/new.ts").unwrap(), Some(b"".as_slice()));
            assert_eq!(after.list("src").unwrap(), ["main.ts", "new.ts"]);
            views.push(before);
        }
        assert_eq!(views[0].files, views[1].files);
        let view = &views[0];
        assert_eq!(view.read("src/main.ts").unwrap(), Some(original));
        assert_eq!(view.read("src/new.ts").unwrap(), None);
        assert_eq!(view.read("node_modules/pkg/index.ts").unwrap(), None);
        assert_eq!(view.list("").unwrap(), ["package-lock.json", "src"]);
        assert_eq!(view.list("src").unwrap(), ["main.ts"]);
        assert_eq!(view.list("outside"), Err(ViewError::Policy));
        for path in [
            "src/private.ts",
            "../node_modules/@types/pkg/index.d.ts",
            "SRC/main.ts",
        ] {
            assert_eq!(view.read(path), Err(ViewError::Policy));
        }
    }

    #[test]
    fn revalidation_rejects_replaced_and_changed_inputs() {
        let root = tempdir().unwrap();
        let path = root.path().join("file");
        fs::write(&path, "before").unwrap();
        let mut budget = MAX_TOTAL;
        let (record, _) = Observation::acquire(&path, &mut budget, MAX_FILE).unwrap();
        fs::write(&path, "after").unwrap();
        assert_eq!(record.verify(&path), Err(ViewError::Changed));
        let (record, _) = Observation::acquire(&path, &mut budget, MAX_FILE).unwrap();
        fs::rename(&path, root.path().join("original")).unwrap();
        fs::write(&path, "after").unwrap();
        assert_eq!(record.verify(&path), Err(ViewError::Changed));
    }

    #[test]
    fn ambiguous_or_denied_paths_are_never_reported_missing() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        fs::create_dir(root.join("src")).unwrap();
        fs::write(root.join("src/main.ts"), b"").unwrap();
        for names in [
            &["../outside"][..],
            &["Src/main.ts"],
            &["src/MAIN.ts"],
            &["src"],
            &["src/main.ts/child"],
            &["x", "X"],
            &["x", "x/y"],
            &["Dir/x", "dir/y"],
        ] {
            assert!(
                matches!(FileView::capture(root, &[], names), Err(ViewError::Policy)),
                "{names:?}"
            );
        }
        assert!(matches!(
            FileView::capture(root, &["missing.ts"], &["missing.ts"]),
            Err(ViewError::Missing)
        ));
    }

    #[test]
    fn deployment_rechecks_required_absences_without_opening_shadow_files() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let path = "nested/node_modules/tslib";
        let capture = || FileView::deployed(root, &["app.js"], &[path]);
        fs::write(root.join("app.js"), b"export {};").unwrap();
        assert_eq!(capture().unwrap().read(path), Ok(None));
        fs::create_dir_all(root.join("nested/node_modules")).unwrap();
        fs::write(root.join(path), [0xff]).unwrap();
        assert!(matches!(capture(), Err(ViewError::Changed)));
        fs::remove_file(root.join(path)).unwrap();
        fs::create_dir(root.join(path)).unwrap();
        assert!(matches!(capture(), Err(ViewError::Changed)));
        fs::remove_dir(root.join(path)).unwrap();
        fs::create_dir(root.join("nested/node_modules/TSLIB")).unwrap();
        assert!(matches!(capture(), Err(ViewError::Policy)));
    }

    #[test]
    fn deployment_uses_the_emit_budget_without_expanding_source_capture() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        fs::write(root.join("app.js"), vec![b' '; 4 << 20]).unwrap();
        fs::write(root.join("more.js"), b";").unwrap();
        assert!(FileView::deployed(root, &["app.js"], &[]).is_ok());
        assert!(matches!(
            FileView::deployed(root, &["app.js", "more.js"], &[]),
            Err(ViewError::Limit)
        ));
        assert!(matches!(
            FileView::capture(root, &["app.js"], &[]),
            Err(ViewError::Limit)
        ));
    }

    #[test]
    fn reject_invalid_text_and_bound_count_and_bytes() {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let file = root.join("x");
        fs::write(&file, [0xff, 0xfe]).unwrap();
        assert!(matches!(
            FileView::capture(root, &[], &["x"]),
            Err(ViewError::InvalidEncoding)
        ));
        fs::write(&file, vec![b'x'; 65537]).unwrap();
        assert!(matches!(
            FileView::capture(root, &["x"], &[]),
            Err(ViewError::Limit)
        ));
        let names: Vec<_> = (0..257).map(|i| format!("file{i}")).collect();
        let paths: Vec<_> = names.iter().map(String::as_str).collect();
        assert!(matches!(
            FileView::capture(root, &[], &paths),
            Err(ViewError::Limit)
        ));
        for name in &paths[..17] {
            fs::write(root.join(name), vec![0; 65536]).unwrap();
        }
        assert!(FileView::capture(root, &paths[..16], &[]).is_ok());
        assert!(matches!(
            FileView::capture(root, &paths[..17], &[]),
            Err(ViewError::Limit)
        ));
    }

    #[cfg(unix)]
    #[test]
    fn reject_symlink_roots_even_with_directory_suffixes() {
        let dir = tempdir().unwrap();
        let root = dir.path().join("root");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("main.ts"), b"source").unwrap();
        std::os::unix::fs::symlink(&root, dir.path().join("alias")).unwrap();

        let capture = |name: &str| FileView::capture(&dir.path().join(name), &["main.ts"], &[]);
        for name in ["root", "root/", "root/."] {
            assert!(capture(name).is_ok());
        }
        assert_eq!(
            ["alias", "alias/", "alias/."].map(|name| capture(name).err()),
            [Some(ViewError::Policy); 3]
        );
    }

    #[cfg(unix)]
    #[test]
    fn reject_physical_aliases_and_ambiguous_spelling_on_disk() {
        use std::os::unix::fs::symlink;
        let dir = tempdir().unwrap();
        let root = dir.path().join("root");
        fs::create_dir(&root).unwrap();
        let outside = dir.path().join("outside");
        fs::write(&outside, "outside").unwrap();
        fs::hard_link(&outside, root.join("hard")).unwrap();
        symlink(&outside, root.join("symbolic")).unwrap();
        symlink(dir.path(), root.join("escape")).unwrap();
        symlink(root.join("missing"), root.join("dangling")).unwrap();
        fs::write(root.join("case"), "x").unwrap();
        fs::write(root.join("CASE"), "y").unwrap();
        for name in ["hard", "symbolic", "escape/outside", "dangling", "case"] {
            assert!(
                matches!(
                    FileView::capture(&root, &[], &[name]),
                    Err(ViewError::Policy)
                ),
                "{name}"
            );
        }
    }
}
