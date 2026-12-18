use super::view::{FileView, MAX_PATH_BYTES, ViewError, valid_path};
use crate::evidence::codec::{Envelope, MAX_ITEMS, digest, hash, raw, units};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const PROFILE: &str = "ts5.9.3-strict-es2022-esnext-bundler";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SnapshotError {
    View(ViewError),
    Invalid(&'static str),
    Limit,
}

impl std::fmt::Display for SnapshotError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::View(error) => write!(f, "{error}"),
            Self::Invalid(reason) => write!(f, "invalid snapshot: {reason}"),
            Self::Limit => f.write_str("snapshot limit exceeded"),
        }
    }
}

impl std::error::Error for SnapshotError {}
impl From<ViewError> for SnapshotError {
    fn from(value: ViewError) -> Self {
        Self::View(value)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum FileKind {
    Module,
    Config,
    Declaration,
    Lock,
    Package,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ProbeState {
    Present,
    Missing,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileRecord {
    #[serde(with = "raw")]
    pub bytes: Vec<u8>,
    pub digest: String,
    pub encoding: String,
    pub kind: FileKind,
    pub path: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Probe {
    pub path: String,
    pub state: ProbeState,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Alias {
    pub path: String,
    pub target: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Edge {
    pub from: String,
    #[serde(with = "units")]
    pub specifier: Vec<u16>,
    pub to: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RuntimePath {
    pub path: String,
    #[serde(with = "units")]
    pub value: Vec<u16>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Binding {
    pub name: String,
    #[serde(with = "units")]
    pub value: Vec<u16>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Library {
    pub digest: String,
    pub path: String,
}

/// Identities supplied by the caller. Capture does not load the toolchain.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Toolchain {
    pub adapter: String,
    pub compiler: String,
    pub host: String,
    pub libraries: Vec<Library>,
}

/// Explicit read set. A probe's kind is used only when the file exists.
/// Config order and module edges are supplied facts, not inferred by W05.
#[derive(Clone, Debug)]
pub struct SnapshotRequest {
    pub aliases: Vec<Alias>,
    pub configs: Vec<String>,
    pub edges: Vec<Edge>,
    pub entry: String,
    pub environment: Vec<Binding>,
    pub files: Vec<(String, FileKind)>,
    pub probes: Vec<(String, FileKind)>,
    pub roots: Vec<String>,
    pub runtime: Vec<RuntimePath>,
    pub tools: Toolchain,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Payload {
    pub aliases: Vec<Alias>,
    pub case: String,
    pub configs: Vec<String>,
    pub edges: Vec<Edge>,
    pub entry: String,
    pub environment: Vec<Binding>,
    pub files: Vec<FileRecord>,
    pub probes: Vec<Probe>,
    pub profile: String,
    pub roots: Vec<String>,
    pub runtime: Vec<RuntimePath>,
    pub symlinks: String,
    pub tools: Toolchain,
}

fn encoding(bytes: &[u8]) -> &'static str {
    if bytes.starts_with(b"\xef\xbb\xbf") {
        "utf8-bom"
    } else {
        "utf8"
    }
}

fn ordered<T>(rows: &[T], key: impl Fn(&T) -> &str) -> bool {
    rows.windows(2).all(|pair| key(&pair[0]) < key(&pair[1]))
}

fn namespace<'a>(paths: impl Iterator<Item = &'a str>) -> bool {
    let mut ids = BTreeSet::new();
    for path in paths {
        if !valid_path(path) || !ids.insert(path.to_ascii_lowercase()) {
            return false;
        }
    }
    ids.iter().all(|path| {
        path.match_indices('/')
            .all(|(i, _)| !ids.contains(&path[..i]))
    })
}

impl SnapshotRequest {
    // The wire decoder bounds arrays before deserializing. Bound the equivalent
    // in-memory request before opening files, copying metadata or sorting it.
    fn check_limits(&self) -> Result<(), SnapshotError> {
        if [
            self.aliases.len(),
            self.configs.len(),
            self.edges.len(),
            self.environment.len(),
            self.files.len(),
            self.probes.len(),
            self.roots.len(),
            self.runtime.len(),
            self.tools.libraries.len() + 3, // envelope dependencies
        ]
        .into_iter()
        .any(|n| n > MAX_ITEMS)
        {
            return Err(SnapshotError::Limit);
        }
        let too_long = |s: &str| s.len() > MAX_PATH_BYTES;
        if too_long(&self.entry)
            || self.roots.iter().chain(&self.configs).any(|s| too_long(s))
            || self
                .files
                .iter()
                .chain(&self.probes)
                .any(|(s, _)| too_long(s))
            || self
                .aliases
                .iter()
                .any(|a| too_long(&a.path) || too_long(&a.target))
            || self
                .edges
                .iter()
                .any(|e| too_long(&e.from) || too_long(&e.to) || e.specifier.len() > 4096)
            || self
                .environment
                .iter()
                .any(|b| b.name.len() > 128 || b.value.len() > 4096)
            || self
                .runtime
                .iter()
                .any(|r| too_long(&r.path) || r.value.len() > 4096)
            || self
                .tools
                .libraries
                .iter()
                .any(|l| too_long(&l.path) || l.digest.len() > 64)
            || [&self.tools.adapter, &self.tools.compiler, &self.tools.host]
                .iter()
                .any(|d| d.len() > 64)
        {
            return Err(SnapshotError::Limit);
        }
        Ok(())
    }
}

impl Payload {
    pub(crate) fn validate(&self) -> Result<(), SnapshotError> {
        use SnapshotError::Invalid;
        let libs = &self.tools.libraries;
        if self.profile != PROFILE || self.case != "sensitive" || self.symlinks != "reject" {
            return Err(Invalid("profile or path policy"));
        }
        if libs.is_empty()
            || !ordered(libs, |l| &l.path)
            || !namespace(libs.iter().map(|l| l.path.as_str()))
            || !libs.iter().all(|l| digest(&l.digest))
            || ![&self.tools.adapter, &self.tools.compiler, &self.tools.host]
                .iter()
                .all(|d| digest(d))
        {
            return Err(Invalid("toolchain"));
        }
        if !ordered(&self.files, |f| &f.path)
            || !ordered(&self.aliases, |a| &a.path)
            || !ordered(&self.probes, |p| &p.path)
            || !ordered(&self.runtime, |r| &r.path)
            || !ordered(&self.environment, |b| &b.name)
        {
            return Err(Invalid("unsorted or duplicate key"));
        }
        let files: BTreeMap<_, _> = self
            .files
            .iter()
            .map(|f| (f.path.as_str(), f.kind))
            .collect();
        let aliases: BTreeMap<_, _> = self
            .aliases
            .iter()
            .map(|a| (a.path.as_str(), a.target.as_str()))
            .collect();
        let misses = self
            .probes
            .iter()
            .filter(|p| p.state == ProbeState::Missing)
            .map(|p| p.path.as_str());
        if !namespace(files.keys().chain(aliases.keys()).copied().chain(misses)) {
            return Err(Invalid("invalid or ambiguous path"));
        }
        for f in &self.files {
            if f.bytes.len() > 65536
                || f.digest != hash(&f.bytes)
                || encoding(&f.bytes) != f.encoding
                || std::str::from_utf8(&f.bytes).is_err()
            {
                return Err(Invalid("raw file"));
            }
        }
        for alias in &self.aliases {
            let mut target = alias.target.as_str();
            for _ in 0..aliases.len() {
                let Some(next) = aliases.get(target) else {
                    break;
                };
                target = next;
            }
            if !files.contains_key(target) {
                return Err(Invalid("cyclic or unresolved alias"));
            }
        }
        for probe in &self.probes {
            if (probe.state == ProbeState::Present) != files.contains_key(probe.path.as_str()) {
                return Err(Invalid("probe contradicts file inventory"));
            }
        }
        let module = |name: &str| files.get(name) == Some(&FileKind::Module);
        if !self.roots.contains(&self.entry)
            || !self.roots.iter().all(|s| module(s))
            || self.roots.iter().collect::<BTreeSet<_>>().len() != self.roots.len()
        {
            return Err(Invalid("root selection"));
        }
        let config_files: BTreeSet<_> = self
            .files
            .iter()
            .filter(|f| f.kind == FileKind::Config)
            .map(|f| &f.path)
            .collect();
        if config_files.len() != self.configs.len() || config_files != self.configs.iter().collect()
        {
            return Err(Invalid("configuration chain"));
        }
        if !self
            .edges
            .iter()
            .all(|e| module(&e.from) && module(&e.to) && (1..=4096).contains(&e.specifier.len()))
        {
            return Err(Invalid("module edge"));
        }
        for b in &self.environment {
            if !(1..=128).contains(&b.name.len())
                || b.value.len() > 4096
                || !b.name.bytes().enumerate().all(|(i, c)| {
                    c == b'_' || c.is_ascii_uppercase() || (i > 0 && c.is_ascii_digit())
                })
            {
                return Err(Invalid("environment binding"));
            }
        }
        if !self.runtime.iter().all(|r| {
            r.value.len() <= 4096
                && (files.contains_key(r.path.as_str()) || aliases.contains_key(r.path.as_str()))
        }) {
            return Err(Invalid("runtime path"));
        }
        Ok(())
    }
}

/// A validated immutable snapshot. Neither reads nor decoding consult the host.
#[derive(Debug)]
pub struct ProjectSnapshot(Envelope);

impl ProjectSnapshot {
    pub fn decode(bytes: &[u8]) -> Result<Self, SnapshotError> {
        Envelope::decode(bytes).map(Self)
    }
    pub fn encode(&self) -> Vec<u8> {
        self.0.encode()
    }
    pub fn payload(&self) -> &Payload {
        &self.0.payload
    }
    pub fn request_digest(&self) -> &str {
        &self.0.request
    }

    /// Resolve only recorded IDs. A policy denial is never a missing file.
    pub fn read(&self, path: &str) -> Result<Option<&[u8]>, ViewError> {
        let p = self.payload();
        let mut id = path;
        while let Some(alias) = p.aliases.iter().find(|a| a.path == id) {
            id = &alias.target;
        }
        if let Some(f) = p.files.iter().find(|f| f.path == id) {
            return Ok(Some(&f.bytes));
        }
        if p.probes
            .iter()
            .any(|probe| probe.path == id && probe.state == ProbeState::Missing)
        {
            return Ok(None);
        }
        Err(ViewError::Policy)
    }

    pub fn capture(
        root: &Path,
        plan: &SnapshotRequest,
        producer: &str,
    ) -> Result<Self, SnapshotError> {
        plan.check_limits()?;
        if !digest(producer) {
            return Err(SnapshotError::Invalid("producer digest"));
        }
        let required: Vec<_> = plan.files.iter().map(|(path, _)| path.as_str()).collect();
        let optional: Vec<_> = plan.probes.iter().map(|(path, _)| path.as_str()).collect();
        let view = FileView::capture(root, &required, &optional)?;
        let mut kinds = BTreeMap::new();
        for (path, kind) in &plan.files {
            if kinds.insert(path, *kind).is_some() {
                return Err(SnapshotError::Invalid("duplicate file"));
            }
        }
        let mut probes = Vec::new();
        for (path, kind) in &plan.probes {
            if kinds.insert(path, *kind).is_some_and(|k| k != *kind) {
                return Err(SnapshotError::Invalid("conflicting file kinds"));
            }
            let state = if view.read(path)?.is_some() {
                ProbeState::Present
            } else {
                ProbeState::Missing
            };
            probes.push(Probe {
                path: path.clone(),
                state,
            });
        }
        let mut files = Vec::new();
        for (path, kind) in kinds {
            if let Some(bytes) = view.read(path)? {
                files.push(FileRecord {
                    bytes: bytes.to_vec(),
                    digest: hash(bytes),
                    encoding: encoding(bytes).into(),
                    kind,
                    path: path.clone(),
                });
            }
        }
        let mut payload = Payload {
            aliases: plan.aliases.clone(),
            case: "sensitive".into(),
            configs: plan.configs.clone(),
            edges: plan.edges.clone(),
            entry: plan.entry.clone(),
            environment: plan.environment.clone(),
            files,
            probes,
            profile: PROFILE.into(),
            roots: plan.roots.clone(),
            runtime: plan.runtime.clone(),
            symlinks: "reject".into(),
            tools: plan.tools.clone(),
        };
        payload.aliases.sort_by(|a, b| a.path.cmp(&b.path));
        payload.probes.sort_by(|a, b| a.path.cmp(&b.path));
        payload.runtime.sort_by(|a, b| a.path.cmp(&b.path));
        payload.environment.sort_by(|a, b| a.name.cmp(&b.name));
        payload.tools.libraries.sort_by(|a, b| a.path.cmp(&b.path));
        Envelope::seal(payload, producer).map(Self)
    }
}
