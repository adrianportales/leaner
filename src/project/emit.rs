//! W06 driver. Only a pinned worker's two complete, linked responses
//! can produce a build. A build may contain diagnostics and no executable.
use super::{FileKind, Probe, ProbeState, ProjectSnapshot, Toolchain, worker};
use crate::evidence::codec::{digest, hash, output, units};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Result};
use std::path::{Path, PathBuf};

const FRAME_LIMIT: usize = 16 << 20;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum EmitMode {
    Standard,
    Preserve,
    Deny,
    NoEmit,
    Declarations,
    Unchecked,
    Bom,
    Verbatim,
    ImportHelpers,
}

/// Advisory records preserve the canonical protocol representation, including
/// decimal strings for positions and UTF-16 hex for arbitrary JS text.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FrontendFacts {
    pub diagnostics: Vec<Value>,
    pub edges: Vec<CompilerEdge>,
    pub files: Vec<Value>,
    pub gaps: Vec<Value>,
    pub mode: EmitMode,
    pub options: Value,
    pub probes: Vec<Probe>,
    pub symbols: Vec<Value>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum EdgeKind {
    Import,
    Export,
    Dynamic,
    Helper,
    Type,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct CompilerEdge {
    pub from: String,
    pub kind: EdgeKind,
    pub probes: Vec<Probe>,
    #[serde(with = "units")]
    pub specifier: Vec<u16>,
    pub to: Option<String>,
    pub type_only: bool,
}

#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum OutputKind {
    Javascript,
    SourceMap,
    Declaration,
    DeclarationMap,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectOutput {
    #[serde(with = "output")]
    pub bytes: Vec<u8>,
    pub digest: String,
    pub kind: OutputKind,
    pub path: String,
    pub sources: Vec<String>,
}

/// Captured writes in compiler order. Empty blockers apply only to the
/// source check and emit inventory. They do not establish runtime closure.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub struct EmitBundle {
    pub blockers: Vec<String>,
    pub compiler: String,
    pub emit_skipped: bool,
    pub missing: Vec<String>,
    pub mode: EmitMode,
    pub origins: Vec<Value>,
    pub outputs: Vec<ProjectOutput>,
}

#[derive(Debug)]
pub struct ProjectBuild {
    pub request: String,
    pub facts_digest: String,
    pub bundle_digest: String,
    pub facts: FrontendFacts,
    pub bundle: EmitBundle,
}

pub struct ProjectCompiler {
    pub(super) node: PathBuf,
    package: PathBuf,
    tools: Toolchain,
}

fn require(ok: bool, reason: &'static str) -> Result<()> {
    if !ok {
        return Err(io::Error::new(io::ErrorKind::InvalidData, reason));
    }
    Ok(())
}

impl ProjectCompiler {
    /// Both paths must be absolute and selected by the caller outside the
    /// project. The selected Node executable and installation are trusted.
    pub fn new(node: &Path, typescript: &Path) -> Result<Self> {
        require(
            node.is_absolute() && typescript.is_absolute(),
            "expected absolute tool paths",
        )?;
        let bytes = worker::run(node, typescript, "tools", &[], 4096)?;
        let tools: Toolchain = serde_json::from_slice(&bytes)?;
        require(
            tools.adapter == worker::identity()
                && digest(&tools.host)
                && digest(&tools.compiler)
                && !tools.libraries.is_empty()
                && tools.libraries.iter().all(|l| digest(&l.digest))
                && serde_json::to_vec(&tools)? == bytes,
            "invalid project tool inventory",
        )?;
        Ok(Self {
            node: node.into(),
            package: typescript.into(),
            tools,
        })
    }

    /// Supply this exact inventory when capturing the W05 request.
    pub fn tools(&self) -> &Toolchain {
        &self.tools
    }

    pub fn check(&self, snapshot: &ProjectSnapshot, mode: EmitMode) -> Result<ProjectBuild> {
        require(
            snapshot.payload().tools == self.tools,
            "project tool mismatch",
        )?;
        let (input, request) = project_request(snapshot, mode)?;
        let output = worker::run(
            &self.node,
            &self.package,
            "check",
            &serde_json::to_vec(&input)?,
            (FRAME_LIMIT * 2 + 1) as u64,
        )?;
        decode_build(&output, snapshot, mode, request)
    }
}

fn project_request(snapshot: &ProjectSnapshot, mode: EmitMode) -> Result<(Value, String)> {
    let source: Value = serde_json::from_slice(&snapshot.encode())?;
    let payload = json!({"mode":mode, "snapshot":source});
    let raw = serde_json::to_vec(&payload)?;
    let content = hash(&raw);
    let producer = &snapshot.payload().tools.adapter;
    let request = hash(format!("ProjectCheck/1.0\n{producer}\n{content}").as_bytes());
    let input = json!({
        "dependencies":[snapshot.request_digest()], "digest":content,
        "family":"ProjectCheck", "length":raw.len().to_string(),
        "major":"1", "minor":"0", "payload":payload,
        "producer":producer, "request":request
    });
    Ok((input, request))
}

impl ProjectBuild {
    // ProjectBuild is an inspectable record. Check its public fields again
    // when crossing from compiler evidence to executable JavaScript.
    pub(super) fn validate_for_link(&self, snapshot: &ProjectSnapshot) -> Result<()> {
        let (_, request) = project_request(snapshot, self.bundle.mode)?;
        require(
            self.request == request
                && self.facts.mode == self.bundle.mode
                && self.bundle.compiler == snapshot.payload().tools.compiler,
            "project request changed",
        )?;
        require(
            hash(&serde_json::to_vec(&serde_json::to_value(&self.facts)?)?) == self.facts_digest
                && hash(&serde_json::to_vec(&serde_json::to_value(&self.bundle)?)?)
                    == self.bundle_digest,
            "project output or facts changed",
        )?;
        validate_inventory(snapshot, &self.facts, &self.bundle)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Frame {
    dependencies: Vec<String>,
    digest: String,
    family: String,
    length: String,
    major: String,
    minor: String,
    payload: Value,
    producer: String,
    request: String,
}

fn frame(
    bytes: &[u8],
    family: &str,
    producer: &str,
    request: &str,
    deps: &[&str],
) -> Result<Frame> {
    require(
        bytes.len() <= FRAME_LIMIT && bytes.is_ascii(),
        "project frame size or encoding",
    )?;
    let value: Frame = serde_json::from_slice(bytes)?;
    let raw = serde_json::to_vec(&value.payload)?;
    require(
        value.family == family
            && value.major == "1"
            && value.minor == "0"
            && value.producer == producer
            && value.request == request
            && value.dependencies == deps
            && value.length == raw.len().to_string()
            && value.digest == hash(&raw)
            && serde_json::to_vec(&value)? == bytes,
        "inconsistent project frame",
    )?;
    Ok(value)
}

fn decode_build(
    bytes: &[u8],
    snapshot: &ProjectSnapshot,
    mode: EmitMode,
    request: String,
) -> Result<ProjectBuild> {
    let mut lines = bytes.split(|&b| b == b'\n');
    let producer = &snapshot.payload().tools.adapter;
    let parent = snapshot.request_digest();
    let front = frame(
        lines.next().unwrap(),
        "FrontendFacts",
        producer,
        &request,
        &[parent],
    )?;
    let emit = frame(
        lines.next().unwrap_or_default(),
        "EmitBundle",
        producer,
        &request,
        &[parent, &front.digest],
    )?;
    require(lines.next().is_none(), "trailing project response")?;
    let facts = FrontendFacts::deserialize(&front.payload)?;
    let bundle = EmitBundle::deserialize(&emit.payload)?;
    require(
        facts.mode == mode
            && bundle.mode == mode
            && bundle.compiler == snapshot.payload().tools.compiler,
        "wrong project build",
    )?;
    validate_inventory(snapshot, &facts, &bundle)?;
    Ok(ProjectBuild {
        request,
        facts_digest: front.digest,
        bundle_digest: emit.digest,
        facts,
        bundle,
    })
}

fn validate_resolutions(
    snapshot: &ProjectSnapshot,
    facts: &FrontendFacts,
    files: &BTreeSet<&str>,
) -> Result<()> {
    for probe in facts
        .probes
        .iter()
        .chain(facts.edges.iter().flat_map(|e| &e.probes))
    {
        let read = snapshot.read(&probe.path).map_err(io::Error::other)?;
        require(
            read.is_some() == (probe.state == ProbeState::Present),
            "incorrect probe result",
        )?;
    }
    let payload = snapshot.payload();
    let is_module = |id: &str| {
        payload
            .files
            .iter()
            .any(|f| f.path == id && f.kind == FileKind::Module)
    };
    let mut expected = payload.edges.iter();
    let helpers = facts.mode == EmitMode::ImportHelpers;
    require(
        (facts.options["importHelpers"] == true) == helpers,
        "inconsistent importHelpers setting",
    )?;
    for edge in &facts.edges {
        require(
            !edge.specifier.is_empty() && files.contains(edge.from.as_str()),
            "invalid compiler edge",
        )?;
        if matches!(edge.kind, EdgeKind::Helper)
            || edge.specifier.iter().copied().eq("tslib".encode_utf16())
        {
            require(
                helpers
                    && matches!(edge.kind, EdgeKind::Helper)
                    && edge.specifier.iter().copied().eq("tslib".encode_utf16())
                    && !edge.type_only
                    && edge.to.as_deref() == Some("node_modules/tslib/index.d.ts"),
                "invalid helper declaration edge",
            )?;
        }
        let Some(to) = &edge.to else { continue };
        require(files.contains(to.as_str()), "unknown compiler target")?;
        if is_module(&edge.from) && is_module(to) {
            require(
                expected.next().is_some_and(|e| {
                    e.from == edge.from && e.to == *to && e.specifier == edge.specifier
                }),
                "unexpected module edge",
            )?;
        }
    }
    require(expected.next().is_none(), "missing module edge")
}

// Independently require an exact partition into written and missing paths.
// A successful worker exit or a plausible digest cannot fill an omitted write.
fn validate_inventory(
    snapshot: &ProjectSnapshot,
    facts: &FrontendFacts,
    bundle: &EmitBundle,
) -> Result<()> {
    let mut expected = BTreeMap::new();
    let mut files = BTreeSet::new();
    for row in &facts.files {
        let id = row["file"].as_str().unwrap_or_default();
        let file = snapshot.payload().files.iter().find(|f| f.path == id);
        let declaration = row["declaration"].as_bool();
        require(
            files.insert(id)
                && file.is_some_and(|f| {
                    matches!(
                        (f.kind, declaration),
                        (FileKind::Module, Some(false)) | (FileKind::Declaration, Some(true))
                    )
                }),
            "unexpected project source",
        )?;
        if declaration == Some(true) || bundle.mode == EmitMode::NoEmit {
            continue;
        }
        let stem = id
            .strip_suffix(".ts")
            .ok_or_else(|| io::Error::other("unexpected source extension"))?;
        let mut add = |suffix, kind| expected.insert(format!("dist/{stem}{suffix}"), (id, kind));
        if bundle.mode != EmitMode::Declarations {
            add(".js", OutputKind::Javascript);
            add(".js.map", OutputKind::SourceMap);
        }
        add(".d.ts", OutputKind::Declaration);
        add(".d.ts.map", OutputKind::DeclarationMap);
    }
    require(
        snapshot
            .payload()
            .roots
            .iter()
            .all(|r| files.contains(r.as_str())),
        "missing root",
    )?;
    validate_resolutions(snapshot, facts, &files)?;
    let mut js = Vec::new();
    for output in &bundle.outputs {
        let Some((id, kind)) = expected.remove(&output.path) else {
            return Err(io::Error::other("duplicate or unexpected project output"));
        };
        require(
            output.sources == [id] && output.kind == kind && hash(&output.bytes) == output.digest,
            "invalid output origin, kind or bytes",
        )?;
        if kind == OutputKind::Javascript {
            js.push((output.path.as_str(), id));
        }
    }
    for path in &bundle.missing {
        require(expected.remove(path).is_some(), "invalid missing output")?;
    }
    require(expected.is_empty(), "unaccounted project output")?;
    require(
        js.len() == bundle.origins.len()
            && js
                .iter()
                .zip(&bundle.origins)
                .all(|((path, source), origin)| {
                    origin["path"] == *path && origin["source"] == *source
                }),
        "invalid JavaScript origin",
    )?;
    let mut reasons = Vec::new();
    if facts.diagnostics.iter().any(|d| d["category"] == "Error") {
        reasons.push("diagnostics");
    }
    if !facts.gaps.is_empty() {
        reasons.push("unchecked");
    }
    if facts.edges.iter().any(|e| e.to.is_none()) {
        reasons.push("unresolved");
    }
    if bundle.origins.iter().any(|origin| {
        origin["helpers"]
            .as_array()
            .is_some_and(|helpers| helpers.iter().any(|helper| helper["collision"] == true))
    }) {
        reasons.push("helper-collision");
    }
    if bundle.emit_skipped {
        reasons.push("skipped");
    }
    if !bundle.missing.is_empty() {
        reasons.push("incomplete");
    }
    if js.is_empty() {
        reasons.push("no-executable");
    }
    require(bundle.blockers == reasons, "inconsistent project admission")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn response(snapshot: &ProjectSnapshot, facts: Value, bundle: Value) -> Vec<u8> {
        let seal = |family: &str, payload: Value, dependencies: Vec<String>| {
            let raw = serde_json::to_vec(&payload).unwrap();
            Frame {
                dependencies,
                digest: hash(&raw),
                family: family.into(),
                length: raw.len().to_string(),
                major: "1".into(),
                minor: "0".into(),
                payload,
                producer: snapshot.payload().tools.adapter.clone(),
                request: "1".repeat(64),
            }
        };
        let id = snapshot.request_digest().to_owned();
        let front = seal("FrontendFacts", facts, vec![id.clone()]);
        let mut bytes = serde_json::to_vec(&front).unwrap();
        bytes.push(b'\n');
        let emit = seal("EmitBundle", bundle, vec![id, front.digest]);
        serde_json::to_writer(&mut bytes, &emit).unwrap();
        bytes
    }

    #[test]
    fn linked_replies_reject_truncation_extra_data_and_inconsistent_observations() {
        let s = ProjectSnapshot::decode(include_bytes!("../../tests/w05/ok-lf.wire")).unwrap();
        let facts = json!({
            "mode":"standard", "options":{}, "diagnostics":[], "gaps":[], "symbols":[],
            "files":[{"file":"src/main.ts","declaration":false}], "edges":[], "probes":[]
        });
        let bundle = json!({
            "mode":"standard", "compiler":s.payload().tools.compiler, "emitSkipped":true,
            "blockers":["skipped","incomplete","no-executable"], "origins":[], "outputs":[],
            "missing":["dist/src/main.js","dist/src/main.js.map","dist/src/main.d.ts","dist/src/main.d.ts.map"]
        });
        let read = |bytes: &[u8]| decode_build(bytes, &s, EmitMode::Standard, "1".repeat(64));
        let good = response(&s, facts.clone(), bundle.clone());
        assert!(read(&good).is_ok());
        assert!(read(&good[..good.len() - 1]).is_err());
        let mut extra = good.clone();
        extra.push(b'\n');
        assert!(read(&extra).is_err());
        let mut changed = good;
        let byte = changed.iter_mut().find(|b| **b == b'1').unwrap();
        *byte = b'2';
        assert!(read(&changed).is_err());
        for field in ["missing", "blockers"] {
            let mut partial = bundle.clone();
            partial[field] = json!([]);
            assert!(read(&response(&s, facts.clone(), partial)).is_err());
        }
        let mut forged = facts.clone();
        forged["probes"] = json!([{"path":"ambient.d.ts","state":"missing"}]);
        assert!(read(&response(&s, forged, bundle.clone())).is_err());
        let mut phantom = facts;
        phantom["edges"] = json!([{"from":"src/main.ts","to":"hidden.ts","specifier":"002e","probes":[],"kind":"import","typeOnly":false}]);
        assert!(read(&response(&s, phantom, bundle)).is_err());
    }
}
