//! Translate ECMAScript scripts and modules or a closed, pure TypeScript module into Lean 4.

mod ast;
mod body;
mod check;
mod emit;
mod evidence;
mod expressions;
mod ir;
mod javascript;
mod module;
mod names;
mod numbers;
pub mod project;
mod runtime;
mod types;

pub use ir::NumberMode;
pub use javascript::{
    JavaScriptBundle, JavaScriptModule, ModuleRequest, compile_javascript_heap_modules,
    compile_javascript_modules,
};
pub use runtime::dependencies as runtime_dependencies;

use serde::{Deserialize, Serialize};

const MAX_DEPTH: usize = 256;
type Result<T> = std::result::Result<T, Rejection>;

/// Source paths affect diagnostics only.
#[derive(Clone, Debug)]
pub struct CompileOptions {
    pub file_name: String,
    pub namespace: String,
    pub numbers: NumberMode,
}

impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            file_name: "input.ts".into(),
            namespace: "Generated".into(),
            numbers: NumberMode::Js,
        }
    }
}

/// Coordinates are one-based and columns count UTF-16 code units.
#[derive(Clone, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "camelCase")]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub file_name: String,
    pub line: usize,
    pub column: usize,
}

#[derive(Debug, Deserialize)]
struct Rejection {
    offset: usize,
    code: String,
    message: String,
}

impl Rejection {
    fn at_start(code: &str, message: impl Into<String>) -> Self {
        Self {
            offset: 0,
            code: code.into(),
            message: message.into(),
        }
    }
}

/// Translate a single module without executing it. A failure contains only
/// diagnostics, so callers cannot accidentally publish a partial translation.
///
/// ~~~
/// let source = "export const twice = (x: bigint) => x + x;";
/// let lean = leaner::compile(source, &leaner::CompileOptions::default()).unwrap();
/// assert!(lean.contains("def «twice» («x» : Int) : Int"));
/// ~~~
pub fn compile(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::TypeScript)
}

/// Translate a strict ECMAScript module to functions over tagged values.
/// Each function builds a Leaner.Source.Local.Stmt for the supplied arguments.
/// Only NumberMode::Js is supported.
pub fn compile_javascript(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::JavaScript)
}

/// Translate a strict ECMAScript module into reference-aware Lean bytecode.
/// Generated entry points create a fresh realm. The module program remains
/// available for reasoning about calls with a shared heap.
pub fn compile_javascript_heap(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::Heap)
}

/// Parse with the ECMAScript Script goal and lower to the shared Lean heap.
/// A fresh realm supplies the global object. Script and function directive
/// prologues determine strictness. Top-level functions have entry wrappers.
pub fn compile_javascript_script(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::Script)
}

/// Emit a candidate exact-source proof for selected heap programs. The
/// returned text includes the actual heap translation. Check the module
/// in Lean to establish the generated theorem and its input conditions.
pub fn javascript_heap_certificate(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::HeapCertificate)
}

/// Emit a candidate exact-byte proof with the JavaScript translation.
/// Check the resulting file in Lean before relying on its theorem. The CLI
/// does this automatically with `--certify`.
pub fn javascript_certificate(
    source: &str,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Diagnostic>> {
    compile_module(source, options, Mode::Certificate)
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    TypeScript,
    JavaScript,
    Heap,
    Script,
    HeapCertificate,
    Certificate,
}

fn compile_module(
    source: &str,
    options: &CompileOptions,
    mode: Mode,
) -> std::result::Result<String, Vec<Diagnostic>> {
    translate(source, mode, options)
        .map_err(|errors| diagnostics(&options.file_name, source, errors))
}

fn diagnostics(file: &str, source: &str, errors: Vec<Rejection>) -> Vec<Diagnostic> {
    let mut starts = vec![0];
    let mut cr = false;
    for (i, unit) in source.encode_utf16().enumerate() {
        match unit {
            10 if cr => *starts.last_mut().unwrap() = i + 1,
            10 | 13 | 0x2028 | 0x2029 => starts.push(i + 1),
            _ => {}
        }
        cr = unit == 13;
    }
    errors
        .into_iter()
        .map(|error| {
            let line = starts.partition_point(|&start| start <= error.offset);
            Diagnostic {
                code: error.code,
                message: error.message,
                file_name: file.to_owned(),
                line,
                column: error.offset - starts[line - 1] + 1,
            }
        })
        .collect()
}

fn validate_options(
    mode: Mode,
    options: &CompileOptions,
) -> std::result::Result<(), Vec<Rejection>> {
    let namespace = options.namespace.as_str();
    if !namespace
        .as_bytes()
        .first()
        .is_some_and(u8::is_ascii_uppercase)
        || !namespace.bytes().all(|b| b.is_ascii_alphanumeric())
        || matches!(namespace, "Prop" | "Sort" | "Type")
    {
        return Err(vec![Rejection::at_start(
            "L001",
            "Choose a fresh namespace starting with an uppercase ASCII letter, using only letters and digits. Prop, Sort and Type are reserved.",
        )]);
    }
    if mode != Mode::TypeScript && options.numbers != NumberMode::Js {
        return Err(vec![Rejection::at_start(
            "JS_NUMBERS",
            "JavaScript requires --numbers js.",
        )]);
    }
    Ok(())
}

fn translate(
    source: &str,
    mode: Mode,
    options: &CompileOptions,
) -> std::result::Result<String, Vec<Rejection>> {
    validate_options(mode, options)?;
    let namespace = options.namespace.as_str();
    let nodes = if mode != Mode::TypeScript {
        check::javascript_goal(
            source,
            mode == Mode::Script,
            matches!(mode, Mode::Heap | Mode::HeapCertificate),
        )?
    } else {
        check::check(source)?
    };
    compiler_stack(|| {
        if matches!(mode, Mode::Heap | Mode::HeapCertificate | Mode::Script) {
            return javascript::heap::emit(
                ast::Node::root(&nodes),
                source,
                namespace,
                mode == Mode::HeapCertificate,
                mode == Mode::Script,
            );
        }
        if mode != Mode::TypeScript {
            return javascript::emit(
                ast::Node::root(&nodes),
                source,
                namespace,
                mode == Mode::Certificate,
            );
        }
        let model = module::lower(ast::Node::root(&nodes), options.numbers)?;
        Ok(emit::emit(&model, source, namespace, options.numbers))
    })
    .map_err(|e| vec![e])?
    .map_err(|e| vec![e])
}

// Keep recursive lowering independent of the calling application's stack.
fn compiler_stack<T: Send>(run: impl FnOnce() -> T + Send) -> Result<T> {
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .stack_size(32 * 1024 * 1024)
            .spawn_scoped(scope, run)
            .map_err(|e| Rejection::at_start("CLI_IO", e.to_string()))?;
        Ok(worker.join().expect("compiler worker"))
    })
}
