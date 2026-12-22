# lemma architecture

lemma runs JavaScript directly in Lean 4. The executable and the proofs share
one parser and one pure evaluator. The executable handles files and output.
Lean proofs describe what the evaluator does with specific bytes and a modeled
host.

**Current milestone** — R0 runs a bounded arithmetic script. R1 proves its
behavior, including the execution budget for the accepted grammar. The
[next step](#next-step-in-r2) is to run and prove a Boolean function call.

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
   limit. It calls `Lemma.Script.run bytes .console defaultFuel`.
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
5. The CLI checks that every logged value is a safe integer before writing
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

**Which evaluator should I change?** The CLI calls `Lemma.Script.run`.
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
`default_run` therefore covers every accepted script with 8,192 steps.
These results depend on the current grammar and host.

[HelloProof.result](../examples/runtime/HelloProof.lean) applies this machinery
to the exact fixture bytes. [Generate.lean](../test/runtime/Generate.lean)
creates the declaration, [Review.lean](../test/runtime/Review.lean) checks
its statement and dependencies, and [proof.mjs](../test/runtime/proof.mjs)
challenges it with altered inputs. Actual terminal output and agreement with
ECMAScript require separate evidence.

## Next step in R2

Start with this proposed acceptance test. The CLI cannot run it yet.

```js
function flip(x) { return !x; }
console.log(flip(true));
console.log(flip(flip(true)));
```

The expected output is `false` followed by `true`, each on its own line.
The nested call checks that a returned value reaches the caller and becomes
the next argument.

1. **Syntax.** Extend Script beyond `List Log` with a function declaration,
   parameter references, Boolean literals, negation, calls and return. Keep
   source spans. Reject a top-level return before executing any statements.
2. **Execution.** Generalize numeric expression results and console events to
   carry Booleans. Reuse the existing value and binding models where their
   assumptions fit. Give each call a fresh parameter binding and a return
   continuation. Render Booleans in the file host.
3. **Proof.** For each primitive Boolean input, prove that the first call
   returns its negation and a second call restores the input. Preserve the
   existing arithmetic proofs. Repeated calls can execute one body many times,
   so keep the byte-based budget theorem scoped to the grammar it covers
   until a new bound is proved.
4. **Verification.** Exercise both inputs, nested calls, an unresolved name,
   invalid return placement and budget exhaustion. Select matching Test262
   cases and record any unmet harness requirements before counting passes.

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
