# lemmajs architecture

lemmajs runs JavaScript directly in Lean 4. The executable and the proofs share
the file parser and pure execution machines. The executable handles files and output.
Lean proofs describe what the evaluator does with specific bytes and a modeled
host.

**Current milestone** — R0 runs a bounded arithmetic script. R1 proves its
behavior, including the execution budget for the accepted grammar. [R2](#first-r2-function)
now covers direct calls, conditional returns and lexical bindings.

## Follow one script

For [hello.js](../examples/runtime/hello.js), the command
`.lake/build/bin/lemma run examples/runtime/hello.js` prints `7`.

```mermaid
flowchart TD
    A["Main.lean reads file bytes"] --> B
    subgraph Pure["Lemma.Script · pure Lean"]
        B["tokenize · tokens with byte spans"] --> C["Parse · complete program"]
        C --> D["Eval · step the machine"]
        D --> E["Outcome · events and completion"]
    end
    B -->|diagnostic| F["Main.lean reports a source location"]
    C -->|diagnostic| F
    E --> G["Main.lean renders output or reports failure"]
    H["Proofs.lean · Executes"] -.-> C
    H -.-> D
```

1. [Main.lean](../Main.lean) reads up to 4,097 bytes to enforce a 4,096-byte
   limit. It calls `Lemma.Script.runFileBytes bytes .console defaultFuel`.
2. [Lex.lean](../Lemma/Script/Lex.lean) recognizes tokens and preserves byte
   spans and preceding line breaks. [Parse.lean](../Lemma/Script/Parse.lean)
   parses through EOF before execution. A malformed second statement prevents
   output from the first.
3. [Syntax.lean](../Lemma/Script/Syntax.lean) defines `Program` as a list of
   `Log` statements. The argument of `console.log(1 + 2 * 3);` is an addition
   whose right operand is a multiplication. Empty statements and empty blocks
   leave no executable nodes.
4. [Eval.lean](../Lemma/Script/Eval.lean) resolves the console binding, then
   evaluates operands left to right using an explicit stack. It multiplies
   2 by 3 and adds 1 using the binary64 Number model. After 11 steps the
   machine has emitted one numeric log event and completed normally.
5. The CLI checks that every logged Number is a safe integer before writing
   any lines. The event becomes the bytes `37 0a` in hexadecimal. A successful
   model run can still produce a value the CLI declines to print.

The [runtime guide](runtime.md) lists the grammar, diagnostics and exit codes.
A parse diagnostic, a JavaScript throw and an exhausted step budget have
different meanings. Exhaustion alone says nothing about eventual termination.

## Code map

| Location | Responsibility |
|---|---|
| [lakefile.toml](../lakefile.toml), [Main.lean](../Main.lean) | Build the `lemma` executable and implement the file host. |
| [Lemma.lean](../Lemma.lean) | Public library entry point for Script proofs, Number operations and numeric theorems. |
| [Lemma/Script/](../Lemma/Script/) | The grammar, evaluator and proofs used for JavaScript files. Start here for language changes. |
| [Lemma/Runtime/](../Lemma/Runtime/) and [Lemma/Theorems/](../Lemma/Theorems/) | Binary64 representation, arithmetic, bitwise operations and their mathematical properties. |
| [Lemma/Source/Machine.lean](../Lemma/Source/Machine.lean) | Shared step machine, bounded runner and relation for complete executions. |
| [Lemma/Source/](../Lemma/Source/) | Reusable language models, including [values](../Lemma/Source/Value.lean), [bindings](../Lemma/Source/Env.lean), [local execution](../Lemma/Source/Local.lean) and the [heap](../Lemma/Source/Heap.lean). |
| [examples/runtime/](../examples/runtime/) | JavaScript input, independent expected output and checked Lean declaration. |
| [test/runtime/](../test/runtime/), [test/test262/](../test/test262/) | Parser, evaluator, CLI and proof regressions, plus the suite driver and reduced operation fixtures. |
| [vendor/test262/](../vendor/test262/) | Official upstream submodule. [Probe.lean](../test/test262/Probe.lean) checks parsing independently of execution. |
| [specs/](../specs/) | [Delivery order](../specs/09-roadmap.md), [language inventory](../specs/04-ecmascript-runtime.md) and [host design](../specs/05-modules-and-hosts.md). |

**Which evaluator should I change?** The CLI calls `Lemma.Script.runFileBytes`.
[Source/Eval.lean](../Lemma/Source/Eval.lean) describes a separate strict
module with one exported Boolean function and a two-call protocol. Its results
are useful for comparison. Adding a rule there alone leaves the file runner
unchanged. The same distinction applies to the local and heap models.

## What the proofs cover

[Script/Proofs.lean](../Lemma/Script/Proofs.lean) defines `Executes` over
source bytes, a modeled host and an event trace. It requires successful
parsing and a complete execution. The proposition has no step limit.
`run_sound` turns a normal bounded run into that proposition.

For the fixed console host, `normal_iff` characterizes the exact cost and
trace. `parsed_steps` bounds the cost by twice the input byte count.
`default_run` therefore covers every accepted arithmetic script with 8,192 steps.
These results depend on the current grammar and host.

[HelloProof.result](../examples/runtime/HelloProof.lean) applies this machinery
to the exact fixture bytes. [Generate.lean](../test/runtime/Generate.lean)
creates the declaration, [Review.lean](../test/runtime/Review.lean) checks
its statement and dependencies, and [proof.mjs](../test/runtime/proof.mjs)
challenges it with altered inputs. Actual terminal output and agreement with
ECMAScript require separate evidence.

## First R2 function

Run `lemma run examples/runtime/flip.js`.

```js
function flip(x) { return !x; }
console.log(flip(true));
console.log(flip(flip(true)));
```

The expected output is `false` followed by `true`, each on its own line.
The nested call checks that a returned value reaches the caller and becomes
the next argument.

[parseFile](../Lemma/Script/Functions.lean) tokenizes once. It retains
successful arithmetic parses and retries with the extended grammar when
a new token requires it. The extended parser collects declarations before
execution and keeps the executable statements in source order.

[Run.lean](../Lemma/Script/Run.lean) resolves the callee before evaluating
the argument. The invoke frame binds the parameter in a fresh
[environment](../Lemma/Source/Env.lean). A resume frame restores the caller
when the return expression finishes. Repeated calls can run the same body
many times, so the arithmetic step bound does not extend to calls.

For [conditional returns](../examples/runtime/choose.js), the evaluator
saves two possible statement lists while evaluating the condition. Both
include the statements following the `if`. The `run_choose` theorem shows that
once the condition yields a value, one step selects the corresponding path
and the remaining run is identical to evaluating just that path. The theorem
assumes a parsed branch and the model's truthiness rules.

Blocks enter a lexical environment and save the remaining statements.
A normal block exit removes its bindings. A `return` skips the pending block
exits, evaluates its result in the current scope and restores the caller's
locals. The `run_fallthrough`
theorem checks that an empty function body with a pending caller resumes
that caller with `undefined`. A standalone call discards the value, while a
log statement emits it as an event. See [announce.js](../examples/runtime/announce.js).

The [binding example](../examples/runtime/bindings.js) uses separate local
and script environments. Each call gets fresh locals and shares the current
script bindings. On return, changes to those bindings remain visible.
`Env.enter` reserves the names declared directly in a scope before any
initializer runs. The `step_temporal_dead_zone` theorem uses `Env.read_enter`
to show that reading one of those new locals immediately after entry throws a
reference error, even when the name also identifies a global or a function.

[Flip.lean](../Lemma/Script/Flip.lean) proves the two log events and normal
completion for both Boolean inputs using the same byte entry point as the
CLI. It also proves that every successful arithmetic parse retains its
original trace with the default budget.

## Verification commands

Run these from the repository root. [Makefile](../Makefile) defines the same
checks used by [CI](../.github/workflows/verify.yml).

| Command | Evidence |
|---|---|
| `make runtime` | Lean parser and evaluator examples plus isolated CLI output and exit codes. |
| `make proof` | General execution lemmas, fixture theorem replay and audit controls. |
| `make test262` | [Full Test262 inventory](../test/test262/README.md), Script parser diagnostics, execution of eligible variants and a searchable coverage report. |
| `make operations` | Reduced numeric fixtures. These never count as whole test files. |
| `make test` | All four groups. Python and Node drive the tests. The standalone binary runs without Node. |
