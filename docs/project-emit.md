# W06 project checking and emit capture

The [Rust driver](../src/project/emit.rs) checks a [W05 snapshot](snapshot.md)
using a separate TypeScript 5.9.3 program. It returns diagnostics and the
compiler's actual writes, even for a failed check. It never executes the
project or writes its output to the checkout. The single-file TypeScript
compiler and virtual host remain separate.

## Use the project CLI

From the checkout after installing the locked Node packages, try the
[two-module example](../examples/project/project.json). Keep the same
compiler executable for all three commands. The CLI hashes the executable
bytes as the producer ID, so rebuilding the binary can change the digest.

```sh
cargo build --locked
plan=examples/project/project.json
out=target/manifests
mkdir -p "$out"
target/debug/leaner --project inventory "$plan"
target/debug/leaner --project translate "$plan" -o "$out" > target/receipt.json
digest=$(node -p 'require("./target/receipt.json").digest')
target/debug/leaner --project freshness "$plan" -o "$out" --expect "$digest"
```

The example compiles `main.ts` and `units.ts` into eight ordered writes.
The runtime starts at `dist/main.js` and loads `dist/units.js`. Inspect the
generated Lean in `payload.lean.code` of `$out/$digest.json`.

| Operation | Output and exit status |
| --- | --- |
| `inventory` | A `ProjectInventory/1.0` JSON report on stdout. Exit 0 for a closed static inventory. Exit 1 with status `blocked` and the available compiler and loader diagnostics if closure or compiler admission fails. |
| `translate` | The exact `ArtifactManifest` bytes on stdout. With `-o DIR`, publish to an existing directory and print a `ProjectReceipt/1.0` containing the generation digest and status `published`. |
| `freshness` | Rebuild from live inputs, compare with `--expect` and verify every byte of that generation in `-o DIR`. Exit 0 with a `fresh` receipt on success. A different digest, missing generation or changed bytes gives exit 1. No generation is written. |
| `elaborate` | Check a fresh publication with Lean. Return a [proof report](#elaborate-or-certify-a-published-translation) with elaboration status. |
| `certify` | Require a checked byte theorem for one import-free unary export. Unsupported claims and rejected proofs give exit 1. |

The inventory keeps compiler writes, resolution edges and helper origins
under `compiler`. Read `loadPlan.requests` for the actual executable graph.
Compiler strings use the [W06 encoding](#transport-and-trust).
Static closure still permits a later translation failure. Add `--heap`
or `--namespace NAME` consistently to translation and subsequent checks.
The default target uses the local JavaScript machine. Only `elaborate`
and `certify` invoke Lean. Project mode rejects the single-file check
and certificate flags.

Use one UTF-8 `LeanerProject/1.0` JSON object. Use the inventory's parent
directory as the project root and [W05 logical paths](snapshot.md) within
it. Give the inventory file itself a portable name. Unknown fields and
duplicate keys are errors. Tool paths belong to the caller's environment.

- `entry` names a member of the ordered `roots` array. List required
  inputs in `files` as objects with `path` and `kind`. Kinds are `module`,
  `declaration`, `config`, `package` and `lock`.
- Optional `probes` use the same shape. Include every possible missing
  lookup. A probe which becomes present is captured with its declared kind.
- Optional `edges` list successful module-to-module resolutions in compiler
  callback order. Give `from`, `specifier` and `to` as plain strings.
  For a declaration dependency, list the declaration file and probes for
  the earlier missing candidates. Leave that resolution out of `edges`.
- Optional `configs` lists the configuration chain. The current profile
  accepts only an empty list or `["tsconfig.json"]`. Optional `mode`
  defaults to `standard`. Other modes are listed [below](#supported-project-profile).

Select trusted installations via absolute `PATH` entries for Node and
absolute package directories in `LEANER_TYPESCRIPT` and `LEANER_ACORN`.
Packages default to the build checkout's `node_modules`. The CLI
[stages the generation](#publish-and-check-a-translation), rereads the
inventory, recaptures the source view and checks the compiler tool
inventory and Acorn distribution again before publication. An identical
existing generation is reused only after byte verification. Keep
directories and tools stable and select the expected digest from a
trusted receipt. Edits after the last check can escape detection.
Usage, tool and I/O failures return 2. Use `--json` for the diagnostic
array on stderr. A blocked inventory carries its diagnostics in the
report on stdout.

### Check a deployed JavaScript directory

Add `--deployed DIR` to `--project freshness` to compare the runtime files
with the regenerated, verified generation. Use the parent of `dist/` as
`DIR`. This optional check reads files without executing them. For the
example above, make a separate build with the stock TypeScript compiler
and compare it against the same digest.

```sh
node node_modules/typescript/bin/tsc --target es2022 --module esnext \
  --moduleResolution bundler --strict --lib es5 --sourceMap --declaration \
  --declarationMap --rootDir examples/project --outDir target/served/dist \
  examples/project/main.ts
target/debug/leaner --project freshness "$plan" -o "$out" --expect "$digest" \
  --deployed target/served
```

A matching receipt adds `"deployment":"matched"`. Without that field the
receipt makes no statement about deployed files. Missing or changed
modules give `CLI_STALE`, even if the original TypeScript and the stored
manifest are unchanged. Symlinks, hard links, case aliases and nonregular
files are rejected. The same file-view policy applies with a 4 MiB total
byte budget for emitted code.

From Rust, `artifact.verify_deployment(root)?` checks the reachable paths,
SHA-256 values and any [selected helper package metadata](#capture-external-helper-requests).
It can check the deployed files after the source directory has gone away.
Neither check consults unrelated files for executable code. Standalone declarations and
maps do not participate. A source map comment inside JavaScript is part
of the compared bytes. This covers the recorded static module graph on a
stable filesystem. It does not attest a server's URL mapping, headers,
bundling, bootstrap code or behavior after the check.

### Elaborate or certify a published translation

Both operations rebuild a translation for a specific `--expect` digest.
They check the publication and any requested deployment before and after
running Lean. Keep the inventory, sources, tools and directories stable.
Success prints a separate `ProjectProofReport/1.0` JSON object. Neither
operation modifies the publication or reads proof text from it. Read
`elaboration`, `certification` and `deployment` separately.

Try the [one-export fixture](../examples/project/unary.ts) with the same
binary used to publish it. Lean 4.19.0 must be available as `lean` or via
the trusted `LEAN` executable. Use a new output directory or one reserved
for these immutable generations.

```sh
plan=examples/project/unary.json
out=target/project-unary
mkdir -p "$out"
target/debug/leaner --project translate "$plan" -o "$out" > target/unary-receipt.json
digest=$(node -p 'require("./target/unary-receipt.json").digest')
target/debug/leaner --project elaborate "$plan" -o "$out" --expect "$digest" \
  > target/unary-elaboration.json
target/debug/leaner --project certify "$plan" -o "$out" --expect "$digest" \
  > target/unary-proof.json
```

Add `--deployed DIR` to either check to require the deployed JavaScript.
The report names the manifest SHA-256 and target. Its `lean` record gives
the exact checked text, SHA-256, bundled import digests, toolchain, Lean
Git revision and time budget in seconds. Each check rebuilds the required
bundled sources in a private directory. The Lean time limit is 360 seconds
for the local machine and 480 seconds for the heap. A timeout returns
exit 2 without a proof report. Elaboration checks the linked
definitions. It accepts either translation target and leaves
`certification` at `notRequested` with a null `claim`.

Certification adds a [byte theorem](../Leaner/Source/Local/MappedUnary.lean)
to the exact linked code for the local machine. It requires a single
reachable JavaScript module with **no emitted requests**. A self import
is outside this scope. A type-only dependency erased from the emit is allowed. The
supported file has at most 512 bytes, one strict named function export,
one simple parameter, one supported [unary query](../Leaner/Source/Local/Unary.lean)
and the exact final `//# sourceMappingURL=<stem>.js.map` line. The stem
allows ASCII letters, digits, dot, hyphen and underscore. The checker
consumes the newline before the comment and all its bytes. It assigns
no meaning to the map contents.

For the example, `Generated.negate_project_correct.call` relates the
module's initialization, export resolution and normal result to the
linked function's return for every single modeled primitive argument.
The model covers undefined, null, booleans, numbers, BigInts and UTF-16
strings. It assumes strict module semantics and unmodified, unshadowed
intrinsics when used. It excludes objects, symbols, the heap and imported
code. The proof checks the emitted JavaScript. TypeScript checking,
erasure, real engines and deployment behavior remain outside the theorem.

The [Lean audit](../Leaner/Check/Project.lean) reads the original write
separately from the witness, recovers the parameter and operation with
the byte parser and constructs the expected `MappedUnary.Correct` type.
It compares the full kernel type after removing local `let` bindings.
It leaves the predicate and exported constant folded, so a changed premise,
an implication from the claim to itself or a sibling definition fails.
The approved proof applies `MappedUnary.certify` directly to the same six
arguments, a kernel decision for the parse and reflexivity for the body.
The audit also requires exactly `propext` and `Quot.sound` in the axiom
closure. A toolchain change can require review of the proof term shape.

The CLI requires fresh compiled modules, the expected audit marker for
certificates and the pinned Lean revision. The caller still trusts the
executable to supply the right bytes and names, the tool installation
and the formal model. A report is a local record, without a signature or
release assurance. Rebuild and recheck the request to validate it. Never
run Lean text from an untrusted report.

From Rust, `artifact.lean()` returns the linked code.
`ProjectCompiler::certificate_candidate` returns a fresh translation,
the executable identity, export, theorem name and proposed proof text.
That API stops before running Lean. The translation manifest continues
to describe translation alone, even after a successful CLI proof.

### Replay the Boolean application proof

After `npm ci` and `cargo build --locked`, run the following from the
repository root with the pinned Lean on PATH.

```sh
lake build Leaner.Check.Project
LEANER_REQUIRE_LEAN=1 node --test --test-name-pattern='certify a deployed' test/project-proof.test.mjs
```

The [replay](../test/project-proof.test.mjs) compares stock TypeScript's
write with the deployed module and the bytes fixed in the
[independent Lean challenge](../tests/claims/ProjectBoolean.lean).
It imports the fresh project certificate and a separately generated
`Boolean.negate : Bool → Bool` from the [typed fixture](../tests/claims/Boolean.ts).
The latter is a readable view. Its parameter name and TypeScript annotation
differ from those of the [project input](../examples/project/unary.ts).

- `ProjectBoolean.call` retains the single-call equivalence for all modeled
  primitives.
- `ProjectBoolean.twice` restricts inputs to primitive booleans. After one
  initialization and lookup, the first call returns the opposite boolean
  and the second, given the first result, restores the original input.
  The complete traces allow no visible writes or external events.
  The same result holds for the imported readable view.

The [byte derivation](../Leaner/Source/Local/Unary.lean) binds the operand
to the sole parameter. For negation, [TwoCalls](../Leaner/Source/Local/MappedUnary.lean)
uses that binding in the [strict source machine](../Leaner/Source/Eval.lean).
It assumes one ordinary realm, an undefined receiver, one argument per call,
sufficient resources and no interference. Each linked body is checked by
definitional equality to `Unary.target`. The [local machine](../Leaner/Source/Local.lean)
binds the argument, reads it, negates it and returns. Its finite execution
establishes existence and determinism rules out any other complete trace.
The two machines share a runner and primitive representation. The Boolean
result is also stated directly in terms of `Bool.not`.

The test reports elapsed time, checked source size, proof expression object
counts and transitive declaration counts including the root. The last two
are Lean diagnostics and depend on representation and sharing. They are
not release thresholds. The CLI report still describes the one-call byte
certificate. The two-call property is a separate replay under the stated
protocol. Neither the TypeScript erasure nor a particular JS engine is
verified by this replay.

### Replay the two annotated declarations

These are separate proof fixtures. They leave the `--project certify`
grammar and report unchanged. With the locked packages, Rust binary and
pinned Lean available, run the checks from the repository root.

```sh
lake build Leaner.Check.Erasure
LEANER_REQUIRE_LEAN=1 node --test test/erasure.test.mjs test/bigint-machine.test.mjs
```

The [replay](../test/erasure.test.mjs) uses the exact [Boolean source](../tests/claims/Boolean.ts)
and just the `grant` declaration from [Quota.ts](../examples/Quota.ts).
It captures the stock TypeScript 5.9.3 writes for strict ES2022 and
ESNext modules. Each must match a frozen JS body and its complete
source map comment. The test checks the project input and module digests,
absence of runtime requests, JS number policy and the fresh linked Lean
definitions. The model never reads a source map.

1. [Artifact claims](../tests/claims/Artifacts.lean) use the JS byte
   grammars and check each imported project body by definitional equality.
   They require no TypeScript proof. The [audit](../tests/claims/ErasureReview.lean)
   checks that neither artifact proof depends on the TypeScript semantics.
2. [Typed declarations](../Leaner/Source/TypeScript.lean) are exact ASCII
   forms. Negation has a truth table. The grant rule distinguishes depleted
   budget, nonpositive request, fitting request and capped request in
   that order. These rules share the event types with the JS model.
   [Erasure](../Leaner/Check/Erasure.lean) equates complete typed and JS
   traces under the respective byte checks.
3. [Policy claims](../tests/claims/Erasure.lean) connect those traces to
   the linked bodies. Two Boolean calls restore the initial input. For
   all mathematical BigInts `a` and `r`, the helper and the imported
   readable `Quota.grant` return `max 0 (min a r)`.

The caller supplies primitive arguments with exact arity and an undefined
receiver in one ordinary realm, without interference or resource exhaustion.
Annotations impose no runtime guard. Changing `value: boolean` to
`value: unknown` yields the same JS file. The source obligation then fails
while the independently replayed JS theorem still applies. These limited
declarations do not validate arbitrary TypeScript syntax or compiler options.

[QuotaPolicy](../tests/claims/QuotaPolicy.lean) proves a separate property
of the generated Lean definition. With a nonnegative budget and a list of
records, the allocator returns the smaller of the budget and the sum of
positive enabled amounts. A constant-zero implementation still satisfies
the bounds but fails this property on budget 2 and a single enabled
request for 1. Relating the original loop to that list still requires
ordinary dense iteration, stable data properties, absence of reentrant
reads and evidence of no writes or other effects. The theorem says
nothing about fairness or individual recipients.

## Run a capture

Select a trusted Node executable and the directory containing the locked
TypeScript package. Both paths must be absolute. Supply the driver's tool
inventory to the snapshot before capture. For example, with `node`,
`typescript` and `root` as paths, a prepared `SnapshotRequest` called
`plan` and the snapshot producer's SHA-256 in `producer`, use the following
sequence.

```rust
use leaner::project::{EmitMode, ProjectCompiler, ProjectSnapshot};

let compiler = ProjectCompiler::new(node, typescript)?;
plan.tools = compiler.tools().clone();
let snapshot = ProjectSnapshot::capture(root, &plan, producer)?;
let build = compiler.check(&snapshot, EmitMode::Standard)?;
let checked = build.bundle.blockers.is_empty();
```

See the [complete two-file example](../tests/project_emit.rs). The test
removes the source directory before checking both enum modes. A worker
failure, invalid frame or unsupported project returns an error. A compiler
diagnostic is data in `build.facts.diagnostics`. Inspect the result even
when the compiler wrote JavaScript.

## Inspect emitted requests

Call `build.load_plan(&snapshot)` to inspect the static ES module graph
without lowering the program. The [inventory](../src/project/plan.rs)
starts at the entry write, follows imports and re-exports in breadth-first
discovery order and records each module digest once. Every request retains
its importer, kind, optional string specifier, resolved path if available
and half-open UTF-16 range in the emitted file. Repeated requests and
cycles stay visible. No declaration or map supplies an executable edge.

An inventory can succeed with **blockers**. Check `plan.is_closed()`
before relying on static request closure. A missing write or compiler
admission failure keeps it false. Syntax and resolution failures retain
the import chain as inspection continues through reachable siblings.
The static profile rejects import attributes, dynamic imports and parser
candidates for dynamic code. The heap translator has a separate dynamic
load policy. Successful resolution alone says nothing about exported
bindings or support for the module body.

Corrupt capture records, parser tool failures and more than 256 diagnostics
return an error instead of a partial inventory.

### Capture external helper requests

Use `"mode": "importHelpers"` to ask TypeScript to import helpers.
This is a fixed, closed ES module profile. It performs no installation
or search of the machine's packages. Source-written imports still need
a relative `.js` specifier. Only TypeScript's synthetic `tslib` lookup
is admitted as a bare compiler request. The inventory records it
separately from source edges with kind `helper` in `compiler.edges`.

For the [decorator fixture](../test/project-helpers.test.mjs) the inventory
contains these files, in addition to `main.ts`.

| Path | Kind | Role |
| --- | --- | --- |
| `package.json` | `package` | Project package scope, e.g. `{"type":"module"}` |
| `node_modules/tslib/package.json` | `package` | Captured package exports |
| `node_modules/tslib/index.d.ts` | `declaration` | Helper declarations for TypeScript |
| `node_modules/tslib/runtime.js` | `module` | Executable ES module for this example |

The [package reader](../src/project/helper.rs) accepts the following
small metadata shape. Keep `types` first for the compiler. The optional
`require` target stays inactive for ES imports. Include at least one
of `import` and `default`. Each must point to a portable `.js` filename
directly in the package directory. The version takes 1–128 ASCII
letters, digits, dots, plus signs or hyphens.

```json
{
  "name": "tslib",
  "version": "0.0.0",
  "type": "module",
  "exports": {
    ".": {
      "types": "./index.d.ts",
      "import": "./runtime.js",
      "require": "./legacy.cjs",
      "default": "./fallback.js"
    }
  }
}
```

The loader follows [Node's conditional export order](https://nodejs.org/download/release/v22.16.0/docs/api/packages.html#conditional-exports)
for this flat table. It reads the captured package bytes in source
order. The first `import` or `default` entry selects the implementation.
In the example, moving `default` before `import` selects `fallback.js`
even if TypeScript writes exactly the same files. A missing selected
module blocks the load. The loader never retries a later condition.
Duplicate keys, invalid paths, unknown conditions and nested tables
block selection even after a match.

The compiler can request the declaration even when the emitted code
uses no helpers. Only a reachable static `tslib` request selects a runtime
binding. The load plan records the selected condition, target, metadata
path and digest. The manifest carries this decision in
`payload.loadPlan.payload.policy.helper`. The JavaScript digest appears
in the module list. If the implementation may be missing, declare it in
`probes` with kind `module`. Its absence blocks an actual import. A
declaration never supplies code. Only the selected implementation
enters the executable graph through this request. Any other files listed
in the input inventory still affect source freshness. Capture further
compiler probes explicitly. The loader does not discover other package
files.

When a reachable emitted import selects this helper, the root
`package.json` must declare `"type": "module"`. Its name cannot be
`tslib`, which could redirect the request through the project's own
exports. The manifest records the root file's SHA-256 as
`policy.helper.projectDigest` alongside the helper package digest.

With `--deployed`, provide both package files and the executable files
at the recorded paths. The paths in `policy.helper.absent` must stay absent.
For a helper import from `dist/main.js`, neither `dist/package.json` nor
`dist/node_modules/tslib` may exist. Both can redirect a load while
leaving the original JavaScript unchanged. If the entry also imports
`dist/lib/util.js`, the check excludes `dist/lib/package.json` even when
the latter module has no imports. A nested scope could otherwise switch
that file to CommonJS. Only a helper import from inside `dist/lib/`
requires `dist/lib/node_modules/tslib` to be absent. The check rejects
even an empty package directory at a required absence. It never opens
the intervening package's code.
If no reachable code requests the helper, these deployment requirements
do not apply. Source freshness still covers the captured inputs.

The [integration tests](../tests/project_helpers.rs) use a minimal
package and local helper implementations to exercise resolution,
initialization and invalidation. This profile does not support arbitrary
npm packages, the full published `tslib` distribution, bundlers or general
Node resolution.

## Translate the checked JavaScript

For successful builds use the [JavaScript compiler](javascript.md) on
the actual writes. Keep the same snapshot available.

```rust
let options = leaner::CompileOptions::default();
match build.translate_javascript(&snapshot, &options) {
    Ok(linked) => print!("{}", linked.executable.code),
    Err(errors) => {
        for e in errors {
            eprintln!("{}:{}:{} {}", e.file_name, e.line, e.column, e.message);
        }
    }
}
```

The [link step](../src/project/translate.rs) validates the build against
the snapshot, rejects blockers and selects the JavaScript write for the
entry. It resolves imports and re-exports using the captured JavaScript
files, including any emitted helper requests. Declarations, source maps
and compiler resolution edges stay separate. A declaration-only dependency
can satisfy the TypeScript checker and still leave a missing runtime
implementation. An erased type import does not create a runtime request.

`LinkedProject` records the snapshot, check request, facts, emit bundle and
generated Lean digests, together with the reachable JavaScript identities,
requests and Lean program. Regenerate and compare the complete record for
freshness. Changing an implementation can invalidate the proof input even
when the declarations are unchanged. Unreachable writes and map-only
changes can affect capture evidence without changing the execution model.

The [enum freshness test](../test/project-freshness.test.mjs) compares
every write with a separate on-disk compiler run. Changing an inlined
constant changes the entry JavaScript and its result in Lean. Enabling
`preserveConstEnums` alone changes a dependency write without adding an
import to the entry. These builds need separate manifests, even when
the deployed file and the Lean translation match.

Use a trusted checker and a stable file inventory. This stage neither
publishes a deployment nor proves equivalence to the TypeScript source.

## Produce a static translation manifest

Use the [manifest producer](../src/project/manifest.rs) for a closed,
static JavaScript module graph. Supply the SHA-256 of the trusted driver
build as 64 lowercase hex digits in `producer`. The caller identifies that
build. The library does not attest it.

```rust
use leaner::project::{EmitMode, TranslationTarget};

let artifact = compiler.manifest_artifact(
    &snapshot, EmitMode::Standard, &options, TranslationTarget::Heap, &producer,
)?;
let bytes = artifact.bytes();
artifact.stage(output_root)?.publish()?;
```

This runs the pinned project check again. The inventory and linker parse
the actual JavaScript independently using the same parser, then must agree
on the ordered reachable module identities and every resolved request.
Neither reads code through the maps. Both use the selected project Node
executable and a private copy of Acorn 8.15.0's `dist/acorn.js` after
checking its SHA-256. Set `LEANER_ACORN` to the absolute package directory
if it is outside the compiler checkout. The parser worker clears the
environment and has a 60-second deadline and a 32 MiB reply limit per
module. As with W06, the selected installation and its ancestors must be
stable and trusted. The CLI checks the installed Acorn bytes again at
the end of inventory, translation and freshness checks, and on both
sides of elaboration and certification. A bad initial installation is
a tool error (`CLI_ACORN`). A changed or missing parser after capture
gives `CLI_STALE` and withholds the result. Rust callers can repeat
the digest check with `leaner::project::verify_parser_installation()`.

The [wire format](../specs/03-compiler.md#cp-02--canonical-transport)
uses one `ArtifactManifest` 1.0 envelope with a nested `LoadPlan` 1.0
envelope. The manifest is limited to 32 MiB. Payload digests cover compact
UTF-8 JSON with sorted keys, decimal strings for counts and offsets, and
no trailing newline. The generation digest covers the complete outer
envelope. The generated Lean text is a UTF-8 string. Its own digest covers
the exact decoded file bytes.

- The shared request ID hashes the ASCII lines `ProjectTranslationRequest/1.0`,
  producer hex and the SHA-256 hex of the canonical `payload.request`, joined
  by LF with no trailing LF. The request binds the W06 request, entry, mode,
  target, namespace, profile and policy digest.
- The plan lists entry, reachable writes in discovery order, request sites,
  runtime path bindings and the static loader policy. Its dependencies are
  the snapshot request ID, emit bundle digest, Acorn digest and embedded
  parser adapter digest, in that order. The adapter consists of
  `src/javascript/fragments.cjs`, one LF and `src/javascript.cjs`.
- The manifest dependencies are the snapshot request ID and the payload
  digests of the facts, bundle and load plan, followed by the Lean file
  digest. Materials include file identities, probes, ordered compiler
  edges, effective options and all writes. Keep the original snapshot,
  facts and bundle separately to replay their full contents.
- The origin table carries the compiler's advisory statement and helper
  information. Inline helper identities and dependency names are distinct
  from module requests. A helper import appearing in actual JavaScript
  needs an explicit executable target in the load plan.
- The Lean import list follows the [bundled verifier catalog](../src/runtime.rs)
  in dependency order. The recorded toolchain is the intended version.
  Elaboration and certification both have status `notRequested`.

To check a published manifest, regenerate from a fresh capture, require
the expected generation digest, then call `artifact.verify(output_root)`.
A changed map or previously missing package file can invalidate the
generation while the executable graph and Lean text remain unchanged.
Package bytes participate in input identity. Only the [external helper
profile](#capture-external-helper-requests) selects a package export.

## Publish and check a translation

Both the manifest and the smaller `ProjectTranslation/1.0` record use
the same publisher. Use an existing, dedicated output directory with trusted ancestors. Keep
the directory stable during staging and publication. Given a checked build
and its immutable snapshot, select `TranslationTarget::JavaScript` or
`TranslationTarget::Heap` and handle translation diagnostics before writing.

```rust
use leaner::project::TranslationTarget;

let artifact = build.translation_artifact(&snapshot, &options, TranslationTarget::Heap)?;
let staged = artifact.stage(output_root)?;
staged.publish()?;
println!("{}", artifact.digest());
```

The [publisher](../src/project/publication.rs) writes one
`<sha256>.json` file per generation. The digest covers the exact JSON
bytes. For `build.translation_artifact` these include the
`ProjectTranslation/1.0` schema, target, namespace
and complete `LinkedProject` under `translation`. This includes generated
Lean text and references to capture evidence by digest. Retain the capture
records separately. The file carries no certificate or deployment approval.

Drop the staged value to cancel. Publication rechecks the staged bytes
and creates the destination without replacing anything. On
`AlreadyExists`, call `artifact.verify(output_root)?` before reusing the
file. Verification rejects linked files, truncation and extra bytes.
Consumers select a generation by digest. There is no mutable latest file.

To check freshness against disk, capture again, check again and regenerate
the artifact with the intended target and options. Compare its digest
with the requested generation and run `verify` on the regenerated artifact.
Reusing the original snapshot checks only that snapshot. The API assumes
a filesystem supporting atomic creation without replacement. It does
not guard against hostile path swaps or guarantee crash durability.

## Supported project profile

- Declare explicit ordered `.ts` roots and an entry. An optional single
  `tsconfig.json` may use JSONC and must list the same files in the same
  order. It can restate options set by this invocation. W06 rejects
  discovery, inheritance, references, plugins, logical aliases, environment
  bindings and alternate configurations.
- Use relative `.js` specifiers inside the logical project. The compiler
  performs bundler resolution. W05 edges must match its successful
  module-to-module resolutions in callback order, including repeats.
  Declare every possible negative file lookup. An undeclared lookup is
  a policy failure. Declaration targets and unresolved requests appear
  separately in the compiler graph. In `importHelpers` mode the synthetic
  `tslib` edge targets a declaration. A declared `.d.ts` can supply types
  without supplying runtime code.
- The virtual root is `/project`. The [host](../src/project/host.mjs)
  pins the compiler bytes before loading them and checks `lib.es5.d.ts`
  plus the standard and legacy decorator declaration files. The ES5
  **library** is distinct from the ES2022 **emit target**. The profile
  uses ESNext modules, bundler resolution, strict checks, no ambient
  type packages, LF, declarations and both kinds of external maps.
  It uses no third-party transformers.
- W05 root selection and config bytes remain part of the request identity.
  A mode selects one fixed option change. There is no arbitrary flag
  passthrough.

| Rust mode | Wire tag | Change from the standard invocation |
| --- | --- | --- |
| `Standard` | `standard` | Emit even on errors, with the compiler's default enum erasure |
| `Preserve` | `preserve` | `preserveConstEnums` |
| `Deny` | `deny` | `noEmitOnError` |
| `NoEmit` | `noEmit` | `noEmit` |
| `Declarations` | `declarations` | `emitDeclarationOnly` |
| `Unchecked` | `unchecked` | `noCheck` |
| `Bom` | `bom` | `emitBOM` |
| `Verbatim` | `verbatim` | `verbatimModuleSyntax` |
| `ImportHelpers` | `importHelpers` | [Captured `tslib` declarations and ES helper imports](#capture-external-helper-requests) |

## Interpret the records

[FrontendFacts](../src/project/facts.mjs) retains file-local syntax IDs,
ordered children, declaration and alias links, merged symbols, exports,
advisory types, signatures and constants. Spans index UTF-16 code units in
decoded source after stripping one file BOM. Diagnostics preserve phase,
category, code, message chains and related locations. A diagnostic repeated
by emit remains visible. Human lines and columns are one-based. Global
diagnostics have no invented file. The check audit uses the parser's
directive ranges and file pragmas.

[EmitBundle](../src/project/outputs.mjs) preserves the compiler's order,
output paths under `dist/`, originating files, raw bytes including any
BOM, SHA-256 and `emitSkipped`. Each JavaScript file has a separate
origin record. Source statement forms come from the transformed files
supplied to the write callback. Unknown correspondences stay unknown.
Generated exports have zero-based spans in the emitted text before any
output BOM. A wildcard re-export is distinct from a literal name `"*"`.
Inline helpers record their compiler identity, names, binding, scope and
dependencies. A helper digest covers the UTF-8 compiler template when
available. The output digest always covers the actual bytes. No map is
followed, trusted as a proof or substituted for generated code.

A nonempty `blockers` list prevents checked-source admission. Reasons
include error diagnostics, skipped checks or suppressions, unresolved
compiler edges, detected top-level helper binding collisions, skipped
emit, incomplete writes and absence of executable output. TypeScript can
report `emitSkipped = false` with zero writes under `noEmit`. A declaration
error can leave JavaScript and its map alongside missing declarations.
Neither is admitted. The driver independently checks the declared probes,
module edges, file inventory, output origins, digests and admission reasons.

An empty list covers this source and output check only. TypeScript's
generated syntax inventory is advisory. It provides no independent
ECMAScript early-error check, runtime resolution, deployment evidence or
preservation theorem. W07 must inspect the actual emitted requests.

## Transport and trust

The [embedded worker](../src/project/worker.rs) uses a temporary directory,
clears the environment except for Windows `SystemRoot`, and has a 60-second
deadline and a 512 MiB V8 old-space limit. These are process controls for
trusted tools. They do not provide OS isolation for hostile projects.
The Node executable digest and the ordered library and compiler digests
must match the captured tools. The adapter identity hashes the ordered
list of embedded module names and their lowercase SHA-256 values, each
name and digest followed by LF.

The [protocol](../src/project/protocol.mjs) uses W05 envelope keys and
version 1.0. The `ProjectCheck` payload contains `mode` and the complete
`snapshot` object. Its producer is the adapter digest. Its request ID
hashes the ASCII family/version `ProjectCheck/1.0`, producer hex and
payload digest hex separated by LF with no final LF. A response consists
of exactly two canonical ASCII JSON documents separated by a single LF.
Both echo the request ID and producer. `FrontendFacts` depends on the W05
request ID. `EmitBundle` adds the digest of the facts payload.

Keys are sorted. Integer fields use decimal strings. JS strings such as
token text and messages use `{"utf16":"..."}` with four lowercase hex
digits per code unit. Constant numbers use sixteen big-endian binary64
hex digits. Wire output bytes are hex and become byte vectors in Rust.
Advisory JSON records keep their wire representation. The Rust reader
checks the frame and inventory but does not independently verify the
compiler's binding or type judgments.

Limits include the [W05 input bounds](snapshot.md#framing), 1 KiB of extra
request framing, 16 MiB per response document, 4 MiB of total raw writes,
16,384 syntax nodes per project and syntax depth 256.

## Reproduce the comparison

```sh
cargo test --locked --lib project::
cargo test --locked --test project_emit --test project_manifest --test project_cli
cargo test --locked --test deployment --test project_helpers --test project_certificate
cargo build --locked
node test/build-runtime.mjs
LEANER_REQUIRE_LEAN=1 node --test test/project-*.test.mjs test/typescript-baselines.test.mjs test/typescript-controls.test.mjs
```

The [disk reference](../test/project/reference.mjs) uses fresh temporary
projects and the stock compiler host. [Frozen expectations](../test/project/expected.json)
cover 12 local cases and 66 ordered writes. The [comparison](../test/project-emit.test.mjs)
checks all file bytes, source identities, order, diagnostics and skip
status against separate compiler runs. The [upstream enum baseline
review](../test/corpus/README.md#reconstruct-the-three-typescript-baselines-as-data)
is an independent, static inspection of cached fixtures. A separate
[compile-only check](../test/corpus/README.md#compare-the-typescript-compiler-outputs)
matches the reconstructed references with the pinned compiler, then
compares five strict W06 captures against an independent CompilerHost.
The upstream runner has not been qualified or executed.

The [freshness tests](../test/project-freshness.test.mjs) follow both
an inlined enum and a function reached through a re-export.
In the latter project a change to the leaf function alters just one
of 12 compiler writes. Checking the old digest detects the source edit.
Checking the new digest with `--deployed` detects a stale copy of the
leaf even when the entry and all declarations still match. An erased
type assertion changes only the two maps. It requires new source
evidence while preserving the original load graph and Lean code.
After a failed build and rollback, a fresh directory must produce the
same manifest bytes as the restored project.

The [manifest replay](../test/project-manifest.test.mjs) checks the
[example](../examples/project/project.json) on both translation targets.
Its [test oracle](../test/project/manifest.mjs) reconstructs each complete
envelope from a separate W05 writer, the W06 adapter and a stock TypeScript
disk emit. It derives the runtime request from TypeScript's JavaScript
parser, walks the actual Lean source imports and compares the program
with a reviewed digest for each target. It rejects edited records even
when their internal payload digests have been recomputed. Review any
change to those program digests against the generated code.

Lean runs the two checked programs on four argument pairs and compares
the binary64 results, including both signs of zero. This is regression
evidence for the fixed fixture. The test shares W06's compiler and facts
collector, and makes no claim of general translation correctness.
