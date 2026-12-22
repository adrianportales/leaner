//! Closed static ES module translation evidence. Rebuild all records from
//! the requested snapshot rather than accepting caller-edited build data.
use super::parser::{ACORN, Parser};
use super::plan::inventory_with_parser;
use super::{
    EmitMode, HelperPackage, LoadPlan, ProjectBuild, ProjectCompiler, ProjectSnapshot,
    TranslationArtifact, TranslationTarget,
};
use crate::evidence::codec::{digest, hash};
use crate::javascript::link::compile_with_parser;
use crate::{
    CompileOptions, Diagnostic, JavaScriptBundle, Rejection, check, diagnostics,
    runtime_dependencies,
};
use serde_json::{Value, json};

const MAX_MANIFEST: usize = 32 << 20;

fn encode(value: &Value) -> Vec<u8> {
    serde_json::to_vec(value).expect("JSON value")
}

fn frame(
    family: &str,
    producer: &str,
    request: &str,
    dependencies: Value,
    payload: Value,
) -> Value {
    let bytes = encode(&payload);
    json!({
        "dependencies":dependencies, "digest":hash(&bytes), "family":family,
        "length":bytes.len().to_string(), "major":"1", "minor":"0",
        "payload":payload, "producer":producer, "request":request,
    })
}

impl LoadPlan {
    // The inventory visits sibling edges after failures. The linker stops at
    // the first error. A published translation must agree on the entire graph.
    fn agrees(&self, executable: &JavaScriptBundle) -> bool {
        self.is_closed()
            && self.modules == executable.modules
            && self.requests.len() == executable.requests.len()
            && self
                .requests
                .iter()
                .zip(&executable.requests)
                .all(|(a, b)| {
                    a.importer == b.importer
                        && a.specifier.as_deref() == Some(&b.specifier)
                        && a.resolved.as_deref() == Some(&b.resolved)
                })
    }

    fn payload(&self, snapshot: &ProjectSnapshot, policy: &Value) -> Value {
        let requests: Vec<_> = self
            .requests
            .iter()
            .map(|r| {
                json!({
                    "end": r.end.to_string(), "importer":r.importer, "kind":r.kind,
                    "resolved": r.resolved, "specifier": r.specifier, "start": r.start.to_string(),
                })
            })
            .collect();
        json!({
            "entry": self.entry, "modules": self.modules, "policy": policy,
            "requests": requests, "runtimePaths": snapshot.payload().runtime,
        })
    }
}

fn materials(snapshot: &ProjectSnapshot, build: &ProjectBuild) -> Value {
    let inputs = snapshot.payload();
    let files: Vec<_> = inputs
        .files
        .iter()
        .map(|f| {
            json!({
                "digest":f.digest,"kind":f.kind,"path":f.path,
            })
        })
        .collect();
    let writes: Vec<_> = build
        .bundle
        .outputs
        .iter()
        .map(|w| {
            json!({
                "digest":w.digest, "kind":w.kind, "path":w.path, "sources":w.sources,
            })
        })
        .collect();
    json!({
        "bundle":build.bundle_digest, "compilerEdges":build.facts.edges,
        "compilerOptions":build.facts.options, "compilerProbes":build.facts.probes,
        "compilerRequest":build.request, "configs":inputs.configs, "facts":build.facts_digest,
        "files":files, "probes":inputs.probes, "roots":inputs.roots,
        "snapshot":snapshot.request_digest(),
        "tools":inputs.tools, "writes":writes,
    })
}

impl ProjectCompiler {
    /// Capture compiler results and the static request inventory with the
    /// same trusted parser and Node executable used during publication.
    /// Check the plan's blockers before treating the inventory as closed.
    pub fn inventory(
        &self,
        snapshot: &ProjectSnapshot,
        mode: EmitMode,
    ) -> Result<(ProjectBuild, LoadPlan), Vec<Diagnostic>> {
        let problem = |code, e: std::io::Error| {
            diagnostics(
                &snapshot.payload().entry,
                "",
                vec![Rejection::at_start(code, e.to_string())],
            )
        };
        let build = self
            .check(snapshot, mode)
            .map_err(|e| problem("CLI_PROJECT", e))?;
        let js = build.javascript_inputs(snapshot)?;
        let parser = Parser::new(&self.node).map_err(|e| problem("CLI_ACORN", e))?;
        let graph = inventory_with_parser(
            js.entry,
            &js.files,
            js.blockers,
            js.helper.as_ref(),
            |source| parser.parse(source),
        )?;
        Ok((build, graph))
    }

    /// Recheck the immutable snapshot, require static closure and generate a
    /// sealed ArtifactManifest. Supply the SHA-256 of the trusted producer
    /// build. This operation neither invokes Lean nor certifies the output.
    pub fn manifest_artifact(
        &self,
        snapshot: &ProjectSnapshot,
        mode: EmitMode,
        options: &CompileOptions,
        target: TranslationTarget,
        producer: &str,
    ) -> Result<TranslationArtifact, Vec<Diagnostic>> {
        self.build_manifest(snapshot, mode, options, target, producer)
            .map(|(artifact, _)| artifact)
    }

    pub(super) fn build_manifest(
        &self,
        snapshot: &ProjectSnapshot,
        mode: EmitMode,
        options: &CompileOptions,
        target: TranslationTarget,
        producer: &str,
    ) -> Result<(TranslationArtifact, ProjectBuild), Vec<Diagnostic>> {
        let inputs = snapshot.payload();
        let problem = |code, message: String| {
            diagnostics(&inputs.entry, "", vec![Rejection::at_start(code, message)])
        };
        if !digest(producer) {
            return Err(problem("JS_PROJECT", "Invalid producer digest.".into()));
        }
        let build = self
            .check(snapshot, mode)
            .map_err(|e| problem("CLI_PROJECT", e.to_string()))?;
        let js = build.javascript_inputs(snapshot)?;
        if !js.blockers.is_empty() {
            return Err(js.blockers);
        }
        let parser = Parser::new(&self.node).map_err(|e| problem("CLI_ACORN", e.to_string()))?;
        let graph =
            inventory_with_parser(js.entry, &js.files, vec![], js.helper.as_ref(), |source| {
                parser.parse(source)
            })?;
        let Some(entry) = graph.entry.as_deref().filter(|_| graph.is_closed()) else {
            return Err(graph.blockers);
        };
        let linked = compile_with_parser(
            entry,
            &js.files,
            options,
            target == TranslationTarget::Heap,
            js.helper.as_ref().map(HelperPackage::mapping),
            |source| parser.parse(source),
        )?;
        if !graph.agrees(&linked) {
            return Err(problem(
                "JS_PROJECT",
                "Linked graph differs from the static load plan.".into(),
            ));
        }
        let imports: Vec<_> = runtime_dependencies(&linked.code)
            .map_err(|e| problem("CLI_PROJECT", e.to_string()))?
            .into_iter()
            .map(|(path, text)| {
                json!({
                    "path":format!("Leaner/{path}.lean"), "digest":hash(text.as_bytes())
                })
            })
            .collect();
        let mut policy = json!({
            "attributes":"reject", "conditions":[], "dynamic":"reject", "externalContracts":[],
            "goal":"module", "host":"closedModuleGraph", "numbers":"js", "resolution":"relative-explicit-js",
            "sourceMaps":"advisory",
        });
        if let Some(helper) = &graph.helper {
            policy["conditions"] = json!(["import"]);
            policy["resolution"] = json!("relative-explicit-js-and-tslib");
            policy["helper"] = json!(helper);
        }
        let request = json!({
            "compilerRequest":build.request, "disposition":"translate", "entry":inputs.entry,
            "mode":mode, "namespace":options.namespace, "policy":hash(&encode(&policy)),
            "profile":inputs.profile, "target":target,
        });
        let request_id = hash(
            format!(
                "ProjectTranslationRequest/1.0\n{producer}\n{}",
                hash(&encode(&request))
            )
            .as_bytes(),
        );
        let adapter = hash(check::JAVASCRIPT_ADAPTER.as_bytes());
        let load_plan = frame(
            "LoadPlan",
            producer,
            &request_id,
            json!([
                snapshot.request_digest(),
                build.bundle_digest,
                ACORN,
                adapter
            ]),
            graph.payload(snapshot, &policy),
        );
        let lean_digest = hash(linked.code.as_bytes());
        let dependencies = json!([
            snapshot.request_digest(),
            build.facts_digest,
            build.bundle_digest,
            load_plan["digest"],
            lean_digest
        ]);
        let payload = json!({
            "evidence":{"certification":"notRequested", "elaboration":"notRequested", "translation":"generated"},
            "lean":{"code":linked.code,"digest":lean_digest,"imports":imports,
                "toolchain":include_str!("../../lean-toolchain").trim()},
            "loadPlan":load_plan, "materials":materials(snapshot,&build),
            "origins":build.bundle.origins,
            "parser":{"acorn":ACORN, "adapter":adapter, "edition":"2025", "version":"8.15.0"},
            "request":request,
        });
        let bytes = encode(&frame(
            "ArtifactManifest",
            producer,
            &request_id,
            dependencies,
            payload,
        ));
        if bytes.len() > MAX_MANIFEST {
            return Err(problem(
                "JS_LOAD_LIMIT",
                "Translation manifest exceeds 32 MiB.".into(),
            ));
        }
        Ok((
            TranslationArtifact::from_bytes(bytes, linked, graph.helper),
            build,
        ))
    }
}
