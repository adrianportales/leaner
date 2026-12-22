# How Leaner works

> Historical compiler design. See the [Lean 4 runtime roadmap](../specs/09-roadmap.md) for current priorities.

Leaner helps developers answer questions about code that would be hard to
settle by testing alone. For example, can a function that promises to return
an unsigned number ever return a negative one?

**The goal is to prove properties of the program people actually run.**
Leaner translates code into Lean 4, a language for writing programs and
mathematical proofs. A developer states a property and supplies a proof.
Lean checks the reasoning. A second question matters just as much. Did the
translation preserve the behavior of the original program?

This guide describes the TypeScript implementation on `main` at `0442471`.
The JavaScript work described below was separate at the time of review.

## A real example from VS Code

The repository includes [two functions from VS Code](../examples/vscode/uint.ts).
One of them, `toUint8`, converts a number to a byte, an integer from 0 to 255.
Here is its logic with the named constant written out.

```ts
export function toUint8(v: number): number {
    if (v < 0) return 0;
    if (v > 255) return 255;
    return v | 0;
}
```

Try three inputs in your head. A negative number becomes 0, 300 becomes
255, and 12.9 becomes 12. The last line uses a JavaScript bitwise operation
that converts the value to a signed 32-bit integer.

The [checked proofs](../examples/vscode/VSCodeProofs.lean) cover **every
JavaScript number in the model**, including fractions, infinities and
`NaN`. The result always fits in a byte. Converting it a second time
always gives the same answer.

The companion function, `toUint32`, uses the same operation with a much
higher upper limit. Now the sign matters. Give it 2,147,483,648 and it
returns −2,147,483,648. The [case study](../examples/vscode/README.md)
shows exactly which inputs produce negative results. Both functions have
the same TypeScript return type, `number`. That type alone tells us
neither result.

## How one file becomes a proof

The original compiler handles a restricted subset of TypeScript, one
self-contained file at a time. Its supported functions compute results
without changing external state.

```text
TypeScript file
      │
      ▼
TypeScript compiler  ── reads syntax and checks types
      │
      ▼
Rust compiler driver ── checks support and simplifies the program
      │
      ▼
Generated Lean definitions + Lean models of JavaScript operations
      │
      ▼
Lean proof checker ◀── property and proof supplied by a developer
```

1. **Read the code.** A [small adapter](../src/typescript.cjs) runs the
   TypeScript compiler through Node.js. It asks what the code says and
   what types TypeScript assigns. Leaner never runs the input program
   during translation.
2. **Choose what can be translated.** [Rust](../src/lib.rs) checks the
   supported language rules. If a construct falls outside them, Leaner
   reports the source location and produces no partial translation.
3. **Make the behavior explicit.** Rust converts the accepted code into
   a [simpler internal form](../src/ir.rs). The [output writer](../src/emit.rs)
   turns it into [Lean definitions](../examples/vscode/VSCodeUInt.lean).
   The [runtime models](../Leaner/Runtime/) describe details such as the
   signed conversion in `v | 0`. Those details determine whether the
   theorem is true.
4. **Check the claim.** A separate proof file imports the generated
   definitions. Lean checks that each step establishes the stated
   property under its assumptions. Choosing a useful property remains
   the developer's job.

## Why whole projects need another path

TypeScript usually becomes JavaScript before it runs. Types disappear,
constants can be copied into other files, and the compiler can add code
or imports. The files TypeScript reads to check types can differ from the
files JavaScript loads at runtime.

Imagine a checkout page that imports a tax calculation. Someone changes
the rounding rule in the tax module. The checkout page and the type
signature stay identical, yet customers can pay a different total.
A proof tied only to the checkout file could silently become stale.

To address this, the [project library](../src/project/) on `main` can
capture a [snapshot](snapshot.md) of the declared inputs and record
[what TypeScript produces](project-emit.md), including the exact
JavaScript files. This is separate from the single-file compiler.
Capturing those files establishes which output to examine. Proving how
that output behaves takes further work.

### Where the JavaScript branch fits

At commit `aca9a8e`, the unmerged branch `codex/es-lean-1221` extends this
approach. It follows imports in the generated JavaScript, connects modules,
and translates supported JavaScript into a model that can run inside Lean.

That model needs to track more than a return value. Two variables can
refer to the same object. Changing it through one variable affects what
the other sees. A function can also change the object and then throw an
exception. The model tracks shared objects, the order of operations and
how execution ends so a proof can address those outcomes.

For selected JavaScript patterns, the branch also introduces `--certify`.
Lean independently reads the exact source bytes and checks that the
generated function agrees with that reading for the specified inputs.
This covers a limited set of programs. Connecting the original TypeScript
to the JavaScript produced by TypeScript remains a separate proof obligation.

## How to judge a result

| Evidence | What it establishes |
| --- | --- |
| Rebuilding gives identical files | These inputs and tools reproduced the same output. |
| Node and Lean agree in tests | The observed behavior matched for the cases tested. |
| Leaner runs `--verify` successfully | Lean accepts the generated definitions as well-formed. |
| Lean checks a property proof | The property holds for the Lean definitions under the stated assumptions. |
| A translation certificate checks | The specified source behavior and translation agree within the certificate's scope. |

The original TypeScript path still relies on trust in the translator and
its [input assumptions](semantics.md). A proof about the generated function
alone cannot detect a mistake that changed the function during translation.

The [roadmap](../specs/legacy-roadmap.md) tackles that gap in stages. First
make builds reproducible, then identify the executable files, then prove
that a small translation preserves behavior. Expand to more language
features, libraries and runtime environments as each becomes checkable.
Full TypeScript and JavaScript coverage remains a long-term goal.
