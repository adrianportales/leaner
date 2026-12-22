//! Link checked JavaScript writes and explicitly captured helper modules.
//! Compiler edges can include erased types or omit injected helper requests.
use super::{HelperPackage, OutputKind, ProjectBuild, ProjectSnapshot};
use crate::evidence::codec::hash;
use crate::javascript::link::compile_with_parser;
use crate::{CompileOptions, Diagnostic, JavaScriptBundle, Rejection, check, diagnostics};
use serde::Serialize;

/// Rebuild and compare the complete record for freshness. A changed source
/// check can invalidate evidence even when the JavaScript bytes are equal.
/// This records trusted compiler inputs, without proving TypeScript erasure.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct LinkedProject {
    pub snapshot: String,
    pub request: String,
    pub facts_digest: String,
    pub bundle_digest: String,
    pub lean_digest: String,
    pub executable: JavaScriptBundle,
}

pub(super) struct JavaScriptInputs<'a> {
    pub entry: Option<&'a str>,
    pub files: Vec<(&'a str, &'a str)>,
    pub blockers: Vec<Diagnostic>,
    pub helper: Option<HelperPackage>,
}

impl ProjectBuild {
    /// Translate the entry and reachable JavaScript writes in a checked build.
    /// The caller supplies the same snapshot used for ProjectCompiler::check.
    /// TypeScript, source maps and declarations are never loaded as code.
    pub fn translate_javascript(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        self.translate_with(snapshot, options, false)
    }

    /// Translate checked JavaScript writes into the reference-aware Lean
    /// machine with live imports, module namespaces and mutable objects.
    pub fn translate_javascript_heap(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        self.translate_with(snapshot, options, true)
    }

    fn translate_with(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
        heap: bool,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        let inputs = self.javascript_inputs(snapshot)?;
        let Some(start) = inputs.entry.filter(|_| inputs.blockers.is_empty()) else {
            return Err(inputs.blockers);
        };
        let executable = compile_with_parser(
            start,
            &inputs.files,
            options,
            heap,
            inputs.helper.as_ref().map(HelperPackage::mapping),
            |source| check::javascript_goal(source, false, heap),
        )?;
        Ok(LinkedProject {
            snapshot: snapshot.request_digest().into(),
            request: self.request.clone(),
            facts_digest: self.facts_digest.clone(),
            bundle_digest: self.bundle_digest.clone(),
            lean_digest: hash(executable.code.as_bytes()),
            executable,
        })
    }

    // Capture blockers are data for inventory and fatal for translation.
    // Corrupt records must never reach either path.
    pub(super) fn javascript_inputs<'a>(
        &'a self,
        snapshot: &'a ProjectSnapshot,
    ) -> Result<JavaScriptInputs<'a>, Vec<Diagnostic>> {
        let entry = &snapshot.payload().entry;
        let problem =
            |message| diagnostics(entry, "", vec![Rejection::at_start("JS_PROJECT", message)]);
        self.validate_for_link(snapshot)
            .map_err(|e| problem(e.to_string()))?;
        let mut blockers = Vec::new();
        if !self.bundle.blockers.is_empty() {
            blockers.extend(problem(format!(
                "Project check blocked by {}.",
                self.bundle.blockers.join(", ")
            )));
        }
        let mut files = Vec::new();
        let mut start = None;
        for write in &self.bundle.outputs {
            if write.kind != OutputKind::Javascript {
                continue;
            }
            if write.sources == [entry.as_str()] {
                start = Some(write.path.as_str());
            }
            let source = std::str::from_utf8(&write.bytes)
                .map_err(|_| problem(format!("Invalid UTF-8 in {}.", write.path)))?;
            files.push((write.path.as_str(), source));
        }
        if start.is_none() {
            blockers.extend(problem("Entry has no JavaScript write.".into()));
        }
        let helper = HelperPackage::select(snapshot, self.facts.mode);
        if let Some(file) = helper.as_ref().and_then(|pkg| pkg.implementation(snapshot)) {
            files.push(file);
        }
        Ok(JavaScriptInputs {
            helper,
            entry: start,
            files,
            blockers,
        })
    }
}
