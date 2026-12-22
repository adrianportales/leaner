# Leaner

Leaner runs a small subset of JavaScript directly in **Lean 4**. The first
standalone executable reads a file, parses the entire script, evaluates
arithmetic with the binary64 Number model and writes console output.

## Run the first script

Use [Lean 4.19.0](lean-toolchain) and its bundled Lake to build the executable.

```console
$ lake build leaner
$ .lake/build/bin/leaner run examples/runtime/hello.js
7
```

The [example](examples/runtime/hello.js) evaluates `console.log(1 + 2 * 3);`.
Run the built executable on a compatible system with its system libraries.
It needs no installed Lean, Rust or Node toolchain at runtime.

The [standalone runner](docs/runtime.md) accepts semicolon-terminated
`console.log` calls, small unsigned decimal integers, parentheses, addition
and multiplication. Other syntax, imports and general host APIs remain open.
See the [runtime roadmap](specs/09-roadmap.md) and
[first work packages](specs/10-first-work-packages.md).

## Existing translation tools

The existing compiler translates a subset of ECMAScript 2025 and a separate, statically typed subset of TypeScript into Lean 4. The Rust compiler parses one module at a time without executing it. Unsupported constructs produce source diagnostics before any output is published.

- [JavaScript](docs/javascript.md) uses tagged primitive values and an executable Lean model of strict function calls, mutation, loops and exceptions. The compiler accepts a subset of ECMAScript modules. Full ECMAScript and host environments remain open.
- [TypeScript](docs/semantics.md) uses the pinned TypeScript checker and generates typed Lean definitions for closed, side-effect-free code. The original Rust `compile` API retains this behavior.

**What is proved** depends on the command. `--verify` checks that the generated Lean module elaborates. For selected JavaScript grammars, `--certify` also checks an independent Lean reading of the exact source bytes and proves correspondence with the generated function on its specified input domain. Other proofs concern the generated definitions and rely on the compiler and their stated input assumptions.

## Try the worked proofs

Install stable Rust with Cargo, Node.js 22.13 or later and npm. Run `npm ci` once in this checkout to install Acorn 8.15.0 and TypeScript 5.9.3. Node runs the [JavaScript parser adapter](src/javascript.cjs) or the [TypeScript checker adapter](src/typescript.cjs). Lean is optional for translation. For verification, put Lean and Lake on PATH. The repository pins Lean 4.19.0 in [lean-toolchain](lean-toolchain).

```sh
npm ci
cargo build --locked
cargo run --locked -- --certify --namespace Budget examples/javascript/affordable.js -o examples/javascript/Budget.lean --check
lake build JavaScriptProofs
cargo run --locked -- --namespace Numbers --verify examples/Numbers.ts
npm run verify
```

On Windows, use the x64 Visual Studio Developer PowerShell with the MSVC C++ tools and Windows SDK available. If the linker cannot find `msvcrt.lib`, check that the shell initialized `LIB` for the installation containing those tools. With the local Lean toolchain under `.tools`, set PATH for the current session.

```powershell
$env:Path = (Resolve-Path .tools/lean-4.19.0-windows/bin).Path + ';' + $env:Path
```

### Check a JavaScript function

```js
export function affordable(balance, cost) {
    return balance >= cost * 2n;
}
```

The [generated certificate](examples/javascript/Budget.lean) checks the [input bytes](examples/javascript/affordable.js), parameter bindings, precedence and generated body. The [worked theorems](examples/javascript/JavaScriptProofs.lean) prove the result for every pair of primitive BigInts. The same example proves that a missing cost or any modeled cost other than a BigInt throws `TypeError`. The [guarded division](examples/javascript/guarded.js) and [nullish default](examples/javascript/coalesce.js) examples check that short-circuiting selects the correct value or skips a fault.

Use `cargo run --locked -- --verify examples/javascript/factorial.js` for the broader execution model. Its recursive factorial theorem covers all nonnegative BigInts in that model. See the [JavaScript guide](docs/javascript.md) for supported features, proof examples and limitations.

### Reproduce the M0 baseline

Run `npm run baseline` with Lean and Lake available to build in a fresh directory,
exercise the installed release CLI and save a JSON report in `target/baseline/`.
With a local Linux x86-64 Docker engine, `npm run baseline:linux` builds the
toolchain image and compares two offline workers at the committed revision.
The [baseline guide](docs/baseline.md) explains how to compare two runs, investigate
failures and interpret the [proof audit](test/proofs/README.md). The
[M0 checkpoint](docs/superpowers/plans/2026-12-16-m0.md) tracks results and open work.

### Check a project and capture its outputs

Run the [project CLI](docs/project-emit.md#use-the-project-cli) on an
explicit TypeScript file inventory. It reports compiler writes and the
runtime requests found in the emitted JavaScript. Publish a translation
to a dedicated directory and check its freshness by digest. The
[project proof example](docs/project-emit.md#elaborate-or-certify-a-published-translation)
checks the complete emitted bytes of an import-free unary function
against its linked Lean definition.

```sh
cargo run --locked -- --project inventory examples/project/project.json
```

The opt-in Rust library can check a [project snapshot](docs/snapshot.md)
with TypeScript 5.9.3 and capture its diagnostics, JavaScript, declarations
and maps. See [project emit capture](docs/project-emit.md) for the supported
profile and [M1 checkpoint](docs/superpowers/plans/2026-12-17-m1.md) for
verification results. Use `ProjectBuild::translate_javascript` to translate
the reachable emitted JavaScript. For JavaScript files on disk, supply
dependencies explicitly to the CLI.

```sh
cargo run --locked -- --verify --module lib/api.js=examples/javascript/modules/lib/api.js \
  --module rates.js=examples/javascript/modules/rates.js examples/javascript/modules/main.js
```

### VS Code integer conversions

Leaner translates an [unmodified TypeScript module from VS Code](examples/vscode/uint.ts), including its numeric `const enum`. The [Lean proofs](examples/vscode/VSCodeProofs.lean) establish that `toUint8` always returns a byte and is idempotent. They also establish that `toUint32` returns a negative value exactly for inputs in the closed interval from 2,147,483,648 through 4,294,967,295. The [case study](examples/vscode/README.md) includes the source revision, proof statements, test results and reproduction steps.

### TypeScript numbers

Leaner reads the original `.ts` file. Its type annotations select Lean operations. At execution time TypeScript's `number` has JavaScript's binary64 semantics, which is why the Lean type is called `JS.Number`.

```ts
export function difference(x: number): number {
  return (x + 2) - x;
}
```

The generated [Numbers.lean](examples/Numbers.lean) calls `JS.Number.add` and `JS.Number.sub` separately. Each operation rounds once. The [proofs](examples/NumberProofs.lean) establish both results for [Numbers.ts](examples/Numbers.ts).

- Whenever the mathematical integers `x` and `x + 2` are safe, `difference(x)` returns `2`.
- At `Number.MAX_SAFE_INTEGER`, it returns `1`. The intermediate sum rounds to 2⁵³.

The example also proves that `x === x` is false exactly for NaN. See [the runtime and theorem guide](docs/numbers.md) for the supported operators, numeric representation and proof techniques.

### Bigint quota allocation

[Quota.ts](examples/Quota.ts) processes enabled requests in order. Negative requests get nothing and a request can consume at most the available balance. Leaner converts its loop into a fold in [Quota.lean](examples/Quota.lean). The separate [Proofs.lean](examples/Proofs.lean) imports those definitions and proves the bound by induction over the list.

```lean
theorem allocate_bounds (available : Int) (requests : List Request)
    (h : 0 ≤ available) :
    0 ≤ allocate available requests ∧ allocate available requests ≤ available
```

The theorem covers all finite request lists and all nonnegative budgets in the model. It gives no fairness guarantee. An allocator that always returns zero would also satisfy this bound. The differential tests check actual results on concrete inputs.

For the individual `grant` helper, the [JavaScript source machine](docs/design.md#javascript-source-machine)
also checks the exact result `max(0, min(available, requested))` for all pairs
of primitive bigints in its model. The [fixture proof](tests/claims/Grant.lean)
covers the helper emitted in isolation. The full allocation loop remains
outside the machine's byte grammar.

The [local execution model](docs/design.md#local-execution) also runs Lean
syntax trees with Booleans, BigInts, Numbers, mutable block bindings and
loops. Lean proves that a BigInt countdown reaches zero for every nonnegative
start. See the [JavaScript guide](docs/javascript.md) for the different compiler and certificate grammars.

After editing the TypeScript examples, run `npm run example` to rebuild the compiler, regenerate the Lean modules and rebuild their proofs. Keep your proofs in separate files. Run `npm run verify` to test, check the generated files for freshness, build the Lean project and audit proof dependencies.

## Translate a module

```sh
cargo run -- --namespace Pricing --verify prices.ts -o Pricing.lean
cargo run -- --namespace Pricing --verify --check prices.ts -o Pricing.lean
cargo run --quiet -- --numbers int --json --check counters.ts
```

Use `cargo build --release --locked` for an optimized executable in `target/release`, or `cargo install --path . --locked` to put `leaner` on PATH. Keep Node on PATH. The compiler resolves packages in the build checkout's `node_modules`. For a relocated installation set `LEANER_TYPESCRIPT` and `LEANER_ACORN` to the absolute paths of their respective trusted package directories.

One UTF-8 path is required. Pass `-` for stdin. A named output is replaced atomically only after successful translation and any requested Lean check.

| Option | Effect |
| --- | --- |
| `-o FILE`, `--output FILE` | Write the module to a file. By default the CLI writes to stdout. |
| `--namespace NAME` | Choose a fresh Lean namespace. The default is `Generated`. Use an uppercase ASCII initial and alphanumeric characters. |
| `--javascript` | Read a strict JavaScript module. Automatic for `.js` and `.mjs`. Use it for JavaScript on stdin. |
| `--module ID=FILE` | Supply a JavaScript dependency under its logical path from the entry directory. Repeat for transitive dependencies. Linked modules use ordinary translation. |
| `--certify` | Require a supported JavaScript source certificate and run Lean before writing. Implies `--javascript` and `--verify`. |
| `--numbers js\|reject\|int` | Default `js` uses the binary64 runtime. In TypeScript mode choose `reject` to forbid numbers or `int` for an explicit integer approximation. |
| `--project inventory\|translate\|freshness\|elaborate\|certify` | Use a [project inventory](docs/project-emit.md#use-the-project-cli) as input. In project mode `-o` selects an existing directory. Freshness, elaboration and certification require `--expect DIGEST`. |
| `--deployed DIR` | With project freshness, elaboration or certification, [compare reachable JavaScript](docs/project-emit.md#check-a-deployed-javascript-directory) under the specified directory. |
| `--check` | Validate without writing. With `-o`, require a byte-for-byte match with the existing file, including the source hash. |
| `--verify` | Run Lean on the fresh module before writing or comparing it. Set `LEAN` to override the executable. The timeout is 60 seconds for TypeScript, 180 for ordinary JavaScript and 360 for JavaScript certificates. |
| `--json` | Report failures as a JSON array on stderr. Diagnostics use one-based lines and UTF-16 columns. |
| `--help`, `--version` | Print usage or package version. |

Exit status 0 means success, 1 means translation, verification or freshness failed, and 2 means a usage, environment or I/O error. Choose a namespace unused by the surrounding Lean project. For example, generating `Nat.succ` would collide with the Lean prelude. Use `--verify` and build the actual proof project to catch collisions.

## What translates in the typed TypeScript subset

| TypeScript | Lean |
| --- | --- |
| `number` | `JS.Number` including signed zeros, infinities, subnormals and NaN |
| `bigint` and integer literals ending in `n` | `Int` with exact signed addition, subtraction, multiplication and comparison. Division and remainder require a nonzero literal divisor. Powers require an unsigned literal exponent. |
| `boolean` | `Bool`, including `!`, `&&`, `\|\|` and boolean-only conditions |
| Well-formed `string` | `String`, with concatenation and strict equality |
| Named data-only interfaces and record type aliases | `structure`, typed construction, shorthand fields and projections |
| Dense arrays, including readonly arrays | `List`, literals and iteration. Array length is a `number`. |
| Functions, top-level arrow constants, direct calls and constants | Dependency-ordered `def` declarations |
| Numeric `const enum` declarations and named member reads | Checked constants inlined as binary64 literals in the default `js` mode |
| Local `const`, `let`, assignment and supported arithmetic and bitwise compound assignments | Pure `let` bindings |
| Ternaries, blocks, `if`, `else` and early returns | Lean conditionals and shared local functions for branch continuations |
| `for (const item of items)` updating one outer local | `List.foldl` |
| `number` with `--numbers int` | `Int` under an explicit modeling assumption |

Annotate every parameter. Return and local types can be inferred when unambiguous. Give object literals a named record context and empty arrays an element type. Every function path must return a value. Both sides of a scalar operation need compatible types. Strict equality and inequality are supported on scalars.

In the default binary64 mode, `<`, `<=`, `>` and `>=` can compare a `bigint` and a `number` in either order without rounding the integer.

The compiler rejects imports, arbitrary side effects, object mutation or identity checks, optional fields, array indexing, exceptions, promises, recursion, general loops, casts, coercions, Number exponentiation and mixed arithmetic. It also rejects directives that suppress diagnostics. Extract a pure core into a standalone module and validate incoming values at its boundary.

**Prefer `bigint` for integer proofs.** A `number` parameter with a safe input can still produce an unsafe intermediate. For example, at `x = 9007199254740991`, JavaScript computes `(x + 2) - x` as `1`. The integer model gives `2`. The CLI records the selected model in the generated module. See the [semantic contract](docs/semantics.md) before transferring a result back to the program.

## Rust library API

Add this checkout as a Cargo path dependency. The library uses the same checker as the CLI.

```rust
use leaner::{compile, CompileOptions};

let options = CompileOptions {
    file_name: "twice.ts".into(),
    namespace: "Arithmetic".into(),
    ..Default::default()
};
let source = "export const twice = (x: bigint) => x + x;";
match compile(source, &options) {
    Ok(code) => print!("{code}"),
    Err(diagnostics) => {
        for d in diagnostics {
            eprintln!("{}:{}:{}: {} {}", d.file_name, d.line, d.column, d.code, d.message);
        }
    }
}
```

Use `leaner::compile_javascript` for a JavaScript execution model or `leaner::javascript_certificate` to emit a candidate source proof. Both accept the same arguments. The library leaves running Lean to the caller.

The single-module functions return `Result<String, Vec<Diagnostic>>`. File names influence only diagnostics in those calls. The `numbers` option accepts `NumberMode::Js` (default), `NumberMode::Int` and `NumberMode::Reject`. JavaScript requires `NumberMode::Js`. Use `compile_javascript_modules` with logical paths for a linked bundle. Its result records the entry, reachable module hashes and runtime requests. The CLI adds file I/O, freshness and optional Lean verification.

## Development

- `cargo test --locked` runs Rust unit, integration and documentation tests, including exact regeneration of the worked JavaScript and TypeScript examples. Run `cargo fmt --check` and `cargo clippy --locked --all-targets -- -D warnings` for style and lint checks.
- `npm test` runs the Rust tests, builds the CLI and runs the Node compatibility and differential tests against it. Lean-dependent checks skip if Lean is absent. Set `LEANER_REQUIRE_LEAN=1` to make a missing Lean executable fail the suite.
- `npm run test:node-buffer` checks [72 numeric assertions from Node.js](test/node-buffer/README.md) against native Buffer reads and Leaner-generated arithmetic. The fixtures run offline.
- `npm run test:test262` runs [Test262 numeric checks](test/test262/README.md) on Node.js, the Lean source machine and Leaner-generated Lean. These cover 1,286 BigInt arithmetic results, 152 BigInt–Number comparisons, 110 conversions and 23 Number division checks. Another 12 BigInt cases check exceptions on Node and the machine and rejection by the typed compiler. The JavaScript and project-emit paths each translate all 1,450 BigInt cases, including the 12 exceptions. With Docker and a pinned cache, use `npm run test:test262:bigint:reference` or `npm run test:test262:reference` for the original BigInt or division scripts.
- `npm run verify` also requires Lean and Lake. CI runs this command with Lean required.
- [Compiler design](docs/design.md) explains the translation, the trust boundary, and the next steps toward a checked runtime and compiler.
