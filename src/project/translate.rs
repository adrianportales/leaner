//! Consume exactly the checked JavaScript writes from a captured project.
//! Compiler edges can include erased types or omit injected helper requests.
use super::{OutputKind, ProjectBuild, ProjectSnapshot};
use crate::evidence::codec::hash;
use crate::{
    CompileOptions, Diagnostic, JavaScriptBundle, Rejection, compile_javascript_heap_modules,
    compile_javascript_modules, diagnostics,
};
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

impl ProjectBuild {
    /// Translate the entry and reachable JavaScript writes in a checked build.
    /// The caller supplies the same snapshot used for ProjectCompiler::check.
    /// No source files, source maps, or declarations are loaded as code.
    pub fn translate_javascript(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        self.translate_with(snapshot, options, compile_javascript_modules)
    }

    /// Translate checked JavaScript writes into the reference-aware Lean
    /// machine with live imports, module namespaces and mutable objects.
    pub fn translate_javascript_heap(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        self.translate_with(snapshot, options, compile_javascript_heap_modules)
    }

    fn translate_with(
        &self,
        snapshot: &ProjectSnapshot,
        options: &CompileOptions,
        compile: impl FnOnce(
            &str,
            &[(&str, &str)],
            &CompileOptions,
        ) -> Result<JavaScriptBundle, Vec<Diagnostic>>,
    ) -> Result<LinkedProject, Vec<Diagnostic>> {
        let entry = &snapshot.payload().entry;
        let problem =
            |message| diagnostics(entry, "", vec![Rejection::at_start("JS_PROJECT", message)]);
        self.validate_for_link(snapshot)
            .map_err(|e| problem(e.to_string()))?;
        if !self.bundle.blockers.is_empty() {
            return Err(problem(format!(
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
        let start = start.ok_or_else(|| problem("Entry has no JavaScript write.".into()))?;
        let executable = compile(start, &files, options)?;
        Ok(LinkedProject {
            snapshot: snapshot.request_digest().into(),
            request: self.request.clone(),
            facts_digest: self.facts_digest.clone(),
            bundle_digest: self.bundle_digest.clone(),
            lean_digest: hash(executable.code.as_bytes()),
            executable,
        })
    }
}
