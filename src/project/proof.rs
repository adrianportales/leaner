//! Generate an untrusted proposal for an independently checked byte theorem.
use super::parser::Parser;
use super::{EmitMode, ProjectCompiler, ProjectSnapshot, TranslationArtifact, TranslationTarget};
use crate::ast::Node;
use crate::evidence::codec::hash;
use crate::javascript::mapped_unary;
use crate::names::safe_name;
use crate::{CompileOptions, Diagnostic, JavaScriptModule, Rejection, diagnostics};

/// A proposed Lean file for a single JavaScript export. Constructing it
/// does not invoke Lean or change the evidence in the translation manifest.
pub struct CertificateCandidate {
    pub translation: TranslationArtifact,
    pub module: JavaScriptModule,
    pub export: String,
    pub theorem: String,
    pub code: String,
}

impl ProjectCompiler {
    /// Rebuild the local-machine translation. Only one reachable, request-free
    /// emitted module with one strict unary export can be a candidate.
    pub fn certificate_candidate(
        &self,
        snapshot: &ProjectSnapshot,
        mode: EmitMode,
        options: &CompileOptions,
        producer: &str,
    ) -> Result<CertificateCandidate, Vec<Diagnostic>> {
        let (translation, build) = self.build_manifest(
            snapshot,
            mode,
            options,
            TranslationTarget::JavaScript,
            producer,
        )?;
        let problem = |code, message: String| {
            diagnostics(
                &snapshot.payload().entry,
                "",
                vec![Rejection::at_start(code, message)],
            )
        };
        let graph = &translation.executable;
        if graph.modules.len() != 1 || !graph.requests.is_empty() {
            return Err(problem(
                "JS_CERTIFICATE",
                "Project certification requires an import-free emitted module.".into(),
            ));
        }
        let module = graph.modules[0].clone();
        let inputs = build.javascript_inputs(snapshot)?;
        let source = inputs
            .files
            .iter()
            .find(|(path, _)| *path == module.path && Some(*path) == inputs.entry)
            .map(|(_, source)| *source)
            .filter(|source| hash(source.as_bytes()) == module.sha256)
            .ok_or_else(|| problem("JS_PROJECT", "Missing exact linked entry bytes.".into()))?;
        // The checker reduces a literal list of bytes. Bound growth of both
        // the witness text and the proof term before constructing either.
        if source.len() > 512 {
            return Err(problem(
                "JS_CERTIFICATE",
                "Unary project certificates support at most 512 JavaScript bytes.".into(),
            ));
        }
        let parser = Parser::new(&self.node).map_err(|e| problem("CLI_ACORN", e.to_string()))?;
        let tree = parser
            .parse(source)
            .map_err(|e| diagnostics(&module.path, source, e))?;
        let stem = module
            .path
            .rsplit('/')
            .next()
            .and_then(|file| file.strip_suffix(".js"))
            .unwrap_or_default();
        let (export, witness) = mapped_unary(source, stem, Node::root(&tree)).ok_or_else(|| {
            problem(
                "JS_CERTIFICATE",
                "Expected one supported unary export and its exact source map trailer.".into(),
            )
        })?;
        let namespace = &options.namespace;
        let target = safe_name(&export);
        let theorem = format!("{namespace}.{target}_project_correct");
        let linked = translation.lean();
        // Keep the challenge independent of the witness printer. The Lean
        // audit derives the requested operation from the original write.
        let bytes = source.as_bytes();
        let code = format!(
            r#"import Leaner.Source.Local.MappedUnary
import Leaner.Check.Project
{linked}
namespace {namespace}
{witness}
end {namespace}

set_option maxRecDepth 4096 in
run_cmd do
  Leaner.Check.auditUnary {bytes:?} "{stem}" "{export}"
    "{namespace}.{target}".toName "{theorem}".toName
"#
        );
        Ok(CertificateCandidate {
            translation,
            module,
            export,
            theorem,
            code,
        })
    }
}
