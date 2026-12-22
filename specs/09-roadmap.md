# lemmajs roadmap · ECMAScript on Lean 4

**Goal** — Build a standalone JavaScript runtime in Lean 4. Like Node.js or Bun,
lemmajs should let someone run a file, import modules and write applications that
use host services. Start with a documented subset of ECMA-262 2025. Publish
language coverage and host API compatibility separately. Full compatibility
with a particular Node.js or Bun release is outside the initial scope.

## First user experience

With the [Lake executable](../docs/runtime.md) on PATH, run a file containing
`console.log(1 + 2 * 3);`.

```console
$ lemma run hello.js
7
```

A native executable built with Lake reads the file directly. All parsing and
evaluation happen in Lean 4. Running a script requires no installed Lean
toolchain, JavaScript engine, Rust driver, npm packages or generated Lean file.
Proof development and replay use the pinned Lean toolchain separately.

## Architecture

See the [current code map and first R2 example](../docs/architecture.md) for the implemented execution path.

| Layer | Responsibility |
|---|---|
| Source and syntax | Decode bytes, retain spans, tokenize with parser context, parse Script and later Module goals, enforce early errors before execution. |
| Language runtime | Represent values, environments, realms, references, heap objects and completion records. Implement ECMAScript abstract operations once. |
| Execution | Evaluate syntax with explicit state, evaluation order and resumable steps. Expose normal completion, throws, host requests and resource limits distinctly. |
| Host | A Lean CLI handles file entry, output, module loading and eventually the event loop. Keep OS effects behind explicit requests and responses. |
| Proofs | Import the parser and execution rules as a Lean library. Prove claims about source bytes, initial state, results and observable events under stated host assumptions. |

Keep the language model pure. The executable host performs IO. Tests and proofs
can supply deterministic responses and inspect the same event trace. If a fast
path replaces an operation, establish its agreement with the model before
extending any proof claim to that path.

## Milestones

These are proposed acceptance criteria. Start with [the first work packages](10-first-work-packages.md).

| Stage | Deliverable | Evidence required to advance |
|---|---|---|
| R0 · First script | Lean parser, evaluator, console host and standalone CLI for a small arithmetic grammar | Run the example in a clean environment. Check exact stdout, stderr and status. Reject a malformed second statement before any output. |
| R1 · First program proof | A replayable Lean theorem about that file and a reusable evaluation lemma | Check exact source bytes and the single output event. A changed operand must invalidate the original claim. Audit assumptions and replay from a clean checkout. |
| R2 · Functions and control flow | Primitive conversions, declarations, lexical scope, calls, closures, branches, loops and exceptions | Test evaluation order, captured mutation, mixed numeric types and abrupt completion. Prove a function property for all inputs in a stated domain. |
| R3 · Objects and libraries | Identity, prototypes, descriptors, getters, arrays, classes, iterators and standard built-ins | Exercise aliasing, a throwing getter and iterator cleanup. Report passing and missing Test262 cases by feature. |
| R4 · Modules and files | ES module parsing, linking, live bindings, local file resolution, arguments and file IO | Run a multi-file application. Test cycles, missing files, denied access and single initialization. Replay against a deterministic filesystem model. |
| R5 · Async applications | Promise jobs, async functions, timers, event loop, streams and networking | Run a local HTTP application. Test rejection handling, job order, cancellation and shutdown. State permitted schedules for proofs. |
| R6 · Distribution and coverage | Distributable binaries, platform matrix, performance measurements and remaining language features | Reproduce builds, run application and conformance suites, publish unsupported features and track regressions per platform. |

Expand syntax and early errors with each feature. Track remaining clauses,
including dynamic code, regular expressions, generators and shared memory,
against the [language inventory](04-ecmascript-runtime.md). Use separate
host tests for APIs outside ECMA-262. Choose package resolution and any
Node-compatible APIs explicitly as applications require them.

## What a generated proof means

For R1, [the generator](../test/runtime/Generate.lean) produces a
[checked example](../examples/runtime/HelloProof.lean) for the first
script. The statement fixes the source bytes, execution
rules and initial host model. The conclusion requires normal termination and
exactly one console event carrying `7`. Lean checks the proof. A CLI test
separately checks that the real host writes `7\n`.

For R2, prove once that calling `function flip(x) { return !x; }` twice restores
every primitive Boolean input under a specified calling convention. General
claims may require invariants, induction or human guidance. Report unresolved
goals explicitly. A step limit alone cannot prove divergence.

A theorem about this model does not establish that the rules implement all of
ECMA-262 or that a native binary and operating system faithfully implement them.
Track parser correctness against independent grammar rules, semantic review,
conformance tests and program theorems as separate evidence.

## Starting point and release discipline

Reuse [values](../Lemma/Source/Value.lean), [operators](../Lemma/Source/Operators.lean),
the [execution relation](../Lemma/Source/Machine.lean) and
[local statements](../Lemma/Source/Local.lean) where their assumptions fit.
Existing [proof examples](../test/runtime/Eval.lean) show
what can be proved today. The [first script runner](../Lemma/Script/Eval.lean)
uses the Number operations and deterministic machine with a separate Script
grammar and console host.

For each feature record the specification clause, positive and adverse examples,
expected observations and proof scope. Use [Test262](../test/test262/README.md) as the primary suite. Run selected cases directly
through lemmajs as soon as their harness is supported. Keep reference engines
optional for comparison. Count skipped, blocked, failed and passed cases
separately. Record the tested revision, toolchain and evidence digests.
