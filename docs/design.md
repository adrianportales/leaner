# Compiler design

The [JavaScript compiler](javascript.md) accepts strict ECMAScript modules using a separate parser and Lean execution model. The pipeline below describes the original TypeScript compiler. The [source machine](#javascript-source-machine) and [local execution](#local-execution) sections describe shared verification components.

## TypeScript goal and boundary

The original TypeScript program is the source of truth. Leaner derives transparent Lean definitions from it. Proofs live in separate modules, and CI checks both regeneration and the theorems. Rust implements the translation decisions. No model calls, generated axioms or user-provided Lean fragments participate in translation.

The desired theorem is semantic preservation. For each accepted function, related source and target arguments should produce related results under the [value relation](semantics.md). This is a design obligation. Lean currently checks the translated definitions and their downstream theorems. The correspondence from TypeScript to those definitions remains trusted.

## Pipeline

| Stage | Responsibility | Implementation |
| --- | --- | --- |
| Source checking | Parse a virtual ES2022 module, reject diagnostic suppressions, get strict TypeScript diagnostics and symbol identities | [check.rs](../src/check.rs), [typescript.cjs](../src/typescript.cjs), [ast.rs](../src/ast.rs) |
| Module resolution | Register declarations, reject cycles, check initialization order, sort dependencies | [module.rs](../src/module.rs) |
| Type elaboration | Reduce aliases, construct named record types and lists, check model compatibility | [types.rs](../src/types.rs) |
| Expression elaboration | Select supported operators, convert numeric literals, validate contextual literals and direct calls | [expressions.rs](../src/expressions.rs), [numbers.rs](../src/numbers.rs) |
| Control flow | Convert statements, assignments, early returns and loops to pure expressions | [body.rs](../src/body.rs) |
| Typed representation | Store value types and a closed set of operations independently of the TypeScript AST | [ir.rs](../src/ir.rs) |
| Printing | Render Lean terms, encode identifiers and strings, include input hash and numeric model | [names.rs](../src/names.rs), [emit.rs](../src/emit.rs) |
| Numeric runtime | Model the binary64 value set, arithmetic, comparisons, bitwise conversions and proof rules | [Runtime](../Leaner/Runtime), [Theorems](../Leaner/Theorems) |
| Integration | Expose a typed result, print diagnostics, check freshness, optionally call Lean and atomically write output | [lib.rs](../src/lib.rs), [main.rs](../src/main.rs), [verify.rs](../src/verify.rs) |

### Isolation and replay

Each TypeScript compilation invokes the pinned TypeScript API in a fresh Node process. Rust sends the source through stdin as data. The adapter supplies a fixed virtual input and a small set of declaration files from the pinned TypeScript package. It has no project resolver and ignores ambient packages and the caller's working directory. It reports syntax, comments, external references, diagnostics, symbol identities and resolved enum constants. The JSON tree uses flat node indices to avoid serializing parent pointers and cyclic symbols. Rust rejects suppressions and references, reports TypeScript errors and checks the narrower subset because TypeScript permits implicit behaviors the model cannot represent.

To bound recursive work, Leaner reports `L003` for excessive nesting. The compiler allows up to 256 levels of syntax or type nesting, a cumulative depth of 1,024 across active dependency visits (each reference contributes its syntax depth plus one), and 1,024 lowering steps per function. Local declarations, assignments, conditionals and loops each count as steps. The TypeScript checker also has its own resource limits.

Source order and reference traversal determine dependency order and local naming. The emitter omits paths, timestamps and ambient state. It hashes the original UTF-8 input, including comments and line endings, and prints LF output. A change to a comment will invalidate freshness. Use consistent checkout line endings. The digest aids review, while `--check -o` compares the entire newly generated file. The digest is not an authentication mechanism.

TypeScript symbols distinguish shadowed values. User names that could capture builtins, compiler temporaries or special structure declarations are encoded using an injective sequence of hexadecimal code points. The prefix `ts_` is reserved internally. Quoted Lean identifiers preserve names such as `match`. An earlier structure field is in scope in later field types, so references to other records there are root-qualified.

### Dependencies

Depth-first elaboration visits each definition once, emits dependencies first and rejects a back edge. Function declarations can be used before their source position. A top-level arrow has a `const` initializer and must respect that position.

Each function records the largest source position of a constant that must already be initialized for it to run. A value initializer checks that all such positions precede it. This catches a failure that purely sorting declarations could hide.

```ts
const first = readLater();
function readLater(): bigint { return later; }
const later = 1n;
```

The source would access the temporal dead zone of `later`. Reordering it into three valid Lean definitions would conceal a runtime failure. Leaner rejects this module.

### Control flow

A statement represents a transformation of the rest of its block. The front end walks the block in source order for scope, types and write sets. It then composes the transformations in reverse. A return consumes the continuation. A variable update produces a fresh Lean binding whose right-hand side sees the old value.

For example, the shape of a single update becomes a conditional value.

```ts
let total = initial;
if (enabled) total += amount;
return total * 2n;
```

```lean
let total := initial
let total := if enabled then total + amount else total
total * 2
```

When several variables change or an inner path may return early, a local function represents the shared suffix. Its parameters are the outer bindings written by either branch. Each continuing branch passes its latest values. A terminating branch returns directly. This avoids exponentially duplicating the suffix across independent conditionals.

A supported `for...of` becomes `List.foldl` over the input list. The body takes the old accumulator and current item and evaluates to the next accumulator. The empty list returns the initial accumulator. The same shape permits a Lean proof by induction with a strengthened invariant, as in [Proofs.lean](../examples/Proofs.lean).

## Verification

| Check | Failure it can detect |
| --- | --- |
| TypeScript strict checking and negative tests | Source errors, unsupported constructs, unsafe implicit conversions and attempts to suppress diagnostics |
| Lean elaboration with `--verify` | Invalid Lean syntax, unresolved names, incompatible types and namespace collisions |
| Regeneration with `--check -o` | Edited or stale proof inputs and changes in the compiler output |
| Node and Lean differential tests | Wrong precedence, arithmetic, branch state, string encoding, function calls and fold results for the tested inputs |
| Lake build and `#print axioms` | Theorems broken by a new definition, missing imports and unexpected assumptions in the example proof |

Rust tests cover the library API, diagnostics, control flow, CLI file handling and exact regeneration. Differential tests run the Rust executable and execute only trusted repository fixtures. They transpile the same TypeScript source to JavaScript, compute expected values in Node and check concrete Lean equalities with `by decide`. Larger numeric samples compare Lean evaluator output with Node bit patterns. Strings in expected values are independently constructed from scalar codes. The proof project imports the actual generated files, providing a separate integration check.

The compiler, TypeScript parser and resolver, selected language semantics, Lean elaboration and kernel, and correspondence to the deployed artifact are in the trust boundary. A theorem can be true of a mistranslation. Testing cannot rule that out for every program. A different bundler, a caller that bypasses the input relation, or a changed numeric mode also requires renewed review.

## JavaScript source machine

The [Lean source model](../Leaner/Source.lean) is an experiment alongside
the compiler. Its [shared runner](../Leaner/Source/Machine.lean) executes
one transition at a time. A completed run witnesses a finite execution.
Theorems establish that the complete trace is unique, that any finite
execution can be replayed with enough steps, and that resuming from the
residual state preserves the trace. Only `done` signals completion.

The [Boolean machine](../Leaner/Source/Eval.lean) calls the same export
twice. The [BigInt machine](../Leaner/Source/BigInt.lean) makes one call
with two primitive BigInts represented by Lean integers. Both assume a
fresh realm, a strict import-free module, an undefined receiver and enough
resources. The BigInt grammar uses distinct expression types for integer
terms and Boolean tests. It excludes mixed numeric types and coercions.

BigInt operands evaluate left to right. Comparisons use `<=`, Boolean
`||` skips its right side on success, and an early return skips the
remaining body. Addition, subtraction and multiplication are exact.
Division truncates toward zero and remainder follows the dividend's sign.
Division or remainder by zero drops the pending computation and reports
`rangeError` at the call boundary. The model observes the exception kind
only. The CLI still rejects BigInt division and remainder.

The [trace theorem](../Leaner/Source/BigInt/Proofs.lean) relates every
typed BigInt body to a recursive evaluator. Both definitions share the
integer primitives. The [byte checker](../Leaner/Source/BigInt/Check.lean)
admits only six exact UTF-8 layouts, the isolated grant and one function
per arithmetic operator. The correspondence between those layouts, their
trees and ECMA-262 remains a modeling assumption. No general parser,
compiler correctness or deployment guarantee follows.

### Local execution

The [local machine](../Leaner/Source/Local.lean) runs strict function bodies
constructed as Lean syntax trees. Each [value](../Leaner/Source/Value.lean)
has a tag for Boolean, BigInt, binary64 Number, UTF-16 string, `null` or `undefined`. A mutable
binding can hold different types over its lifetime. Logical `&&` and `||`
return the selected operand. The [arithmetic operators](../Leaner/Source/Operators.lean)
raise `TypeError` when mixing BigInt and Number. Comparisons keep the exact
values, so `9007199254740992 < 9007199254740993n` is true.

Each [lexical environment](../Leaner/Source/Env.lean) reserves all its
`let` and `const` bindings on block entry. Reading or writing a name before
its declaration runs raises `ReferenceError`, even when an outer binding
has the same name. Assigning to an initialized constant raises `TypeError`.
The machine rejects duplicate declarations in a scope and misplaced
`break` or `continue` before running the body.

The machine has continuations for loops, switches, labels, cleanup, exception
handling and calls. Normal completion and `continue` in a `for` reach the
update. A `break`, return or exception skips it. A `finally` block can
replace a pending completion. Calls use a fresh parameter environment and
restore the suspended caller on return. The module function table supports
mutual recursion.

The [JavaScript lowerer](../src/javascript.rs) hoists function-scoped
`var` bindings and sequences writes and calls before their uses in pure
expressions. It represents fixed, unaliased local data by separate cells.
No closure or object identity escapes a frame. A pure expression runs in
one step, so machine steps measure control transitions and give no time
or memory bound.

After building `Leaner.Source`, try the following in Lean.

```lean
import Leaner.Source
open Leaner.Source.Local

-- let i = 3n; while (i) { i = i - 1n; } return i;
#eval (start (countdown 3)).map (machine.run 22)
example (n : Nat) : Observes (countdown n) [.returned (.bigint 0)] :=
  (countdown_exact n _).mpr rfl
```

The example returns `0n`. With 21 steps the machine retains a pending
return. A caller can resume from that state. The [loop proofs](../Leaner/Source/Local/Proofs.lean)
establish termination for every natural countdown and exclude every
finite completion of `while (true) {}`. A step limit alone cannot establish
divergence.

The [compatibility proofs](../Leaner/Source/Local/Compatibility.lean) cover
every typed BigInt body and Boolean negation. The [call theorems](../Leaner/Source.lean)
relate their results to the existing checked module traces. The
[local comparisons](../test/local-machine.test.mjs) pair hand-written trees
with 24 strict JavaScript functions in Node. General source parsing and
compiler translation correctness remain open.

### Running the source checks

To run the fixture proofs and local comparisons with the pinned tools installed, set
`LEANER_REQUIRE_LEAN=1` and run the following from the repository root.

```sh
cargo build --locked
node test/build-runtime.mjs
node --test test/claims.test.mjs test/bigint-machine.test.mjs test/local-machine.test.mjs
```

The [BigInt tests](../test/bigint-machine.test.mjs) extract `grant` from
the quota example and compare the isolated TypeScript emit with the pinned
JS bytes before running them in Node. Lean checks the machine and the
generated helper against the same mathematical policy. The test also
checks that the isolated definition equals the one in the generated Quota
module. The arithmetic comparisons with Node cover concrete inputs.

## Evolution toward stronger guarantees

1. **Make the source semantics executable in Lean.** Define a small typed source AST with lexical bindings, evaluation order, structured outcomes and a fuel-independent semantics for terminating folds. Pin a serialization format with source spans and validate it independently. Keep the trusted mapping from a TypeScript parse tree to this AST small and reviewable.
2. **Check each translation.** Emit a source term and evidence alongside each readable definition. Prove local rules for expressions, branch continuations, and folds once. Have Lean compose the rules into a theorem that evaluation on related inputs produces the generated result. A failed certificate must fail the build. The faithfulness of the source encoding to the original TypeScript remains a distinct obligation.
3. **Extend the numeric proofs.** The [binary64 runtime](numbers.md) has a kernel-reducible rounding algorithm and safe integer lemmas. Connect each operation to an independent formalization of the ECMAScript specification, including gradual underflow, signed zero, NaN, and overflow.
4. **Automate range obligations.** Generate and discharge hypotheses for the existing safe integer theorems. For strings, add UTF-16 code units before extending indexing or length. For exceptions and mutable references, first introduce explicit outcomes and a heap model with identity.
5. **Expand only with tests and a semantic rule.** Each new construct needs a positive proof example, rejection cases, differential tests at boundaries and a documented change to the value relation. Recursion also needs a termination measure or an explicit model of divergence.
