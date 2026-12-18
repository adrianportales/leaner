# Leaner, AnTT and Rattle

Comparison as of 18 December 2026, based on Leaner revision `2fa458d` and
Anthropic's public research preview.

Leaner aims to let teams keep an existing TypeScript implementation and
prove properties of what it does. **Today Lean checks properties of the
generated definitions.** Applying those results to a running application
still requires trust in the translation, the runtime model, the build and
the caller's [input assumptions](semantics.md).

## What works today

The [Rust library and CLI](design.md) use TypeScript 5.9.3 through Node
for parsing, strict checking and symbol resolution. Rust checks a narrower
subset, builds a typed intermediate representation and emits deterministic
Lean 4 definitions. Translation never runs the input. Proof authors import
the generated definitions into separate modules.

The translator accepts one closed, side-effect-free module. It maps records
to structures, dense arrays to lists and `bigint` to mathematical integers.
Local updates become fresh bindings, branches can share a continuation and
a single-accumulator loop becomes a left fold. Imports, object mutation,
exceptions, promises and recursion are outside this translator's scope.

Three examples illustrate the mathematics and the limits of each claim.

* [Quota allocation](../examples/Proofs.lean) uses induction on a list
  to bound the total between zero and the initial nonnegative budget.
  An allocator that always returns zero also satisfies the bound. Proving
  the intended allocation policy requires a stronger specification.
* [Numeric proofs](../examples/NumberProofs.lean) use a [binary64 model](numbers.md)
  that Lean's kernel can evaluate. It distinguishes signed zeros, handles
  NaN, infinities and subnormals, and rounds to nearest with ties to even.
  For integer inputs, `(x + 2) - x` gives 2 when both x and x + 2 are safe
  integers. At `Number.MAX_SAFE_INTEGER` it gives 1.
* [An unmodified VS Code module](../examples/vscode/uint.ts) uses `v | 0`
  for signed conversion. The [Lean theorem](../examples/vscode/VSCodeProofs.lean)
  characterizes every input for which its generated `toUint32` returns a
  negative number. The interval is [2³¹, 2³² − 1], inclusive.

## What a stronger proof would establish

A separate [project API](project-emit.md) captures a fixed inventory of
inputs, compiler diagnostics and actual JavaScript, declarations and maps
for a restricted project profile. The [M1 checkpoint](superpowers/plans/2026-12-17-m1.md)
records W05 and W06 verification at code revision `060126e`, including an
audit of 63 theorem roots. W07 still needs to determine what the emitted
JavaScript loads. Type-only imports can disappear and the compiler can
introduce helper requests. Source resolution alone cannot settle that question.

The [proof design](../specs/06-proofs.md) calls for **translation validation
on each build**. Rust would supply evidence. A checker proved sound in Lean
would connect the exact JavaScript bytes, their independently defined
semantics, the lowered program and the actual Lean definition used in a
theorem. Correspondence to TypeScript source requires a separate argument
about erasure and other compiler transformations.

For related inputs and environments, let S be the possible source observations
and L the modeled observations. If S ⊆ L, a safety property proved for every
modeled behavior transfers to the source, provided the observations preserve
the property. Exact equivalence requires S = L. The [first planned certificate](../specs/10-first-work-packages.md)
covers an import-free boolean negation, normal return, absence of visible
effects and recovery of the input after two calls.

## How Anthropic's work fits

| System | What is checked | Where trust remains |
| --- | --- | --- |
| Leaner today | Theorems about generated Lean functions | Translation from TypeScript, runtime correspondence and applicability to the deployed code |
| [AnTT](https://github.com/anthropics/rattle/blob/main/antt/README.md) | Proof terms in predicative Cartesian cubical type theory, including Rattle contracts | Checker, assumptions and whether the elaborated statement expresses the intended claim |
| [Rattle](https://github.com/anthropics/rattle) | Contracts on a Rust-like language's intermediate representation (MIR) and backend preservation to executable bytes under an x86-64 Linux model | Source-to-MIR translation, build tools and fidelity of the machine and OS model |

The closest overlap is a team willing to rewrite a critical component.
Rattle offers a route to verified native code. For teams retaining a
JavaScript deployment, the central problem remains showing that the
existing JavaScript behaves as the Lean model predicts.

The most useful near-term reuse is methodological. Rattle's
[threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md)
documents stale proof caches and frontend errors that can leave a valid
proof about the wrong program. Test both failure modes by changing a
dependency behind a stable interface and by changing a generated body
while retaining the original claim. Anthropic's
[Lean compiler example](https://github.com/anthropics/rattle/blob/main/x86-model/x86-demo/README.md)
also shows how to state the observable result independently of proof machinery.

Keep Lean as the primary checker. AnTT could support a research experiment
with a small, independently restated theorem. Its
[Mathlib translation notes](https://github.com/anthropics/rattle/blob/main/antt/mathlib/README.md)
explicitly leave equivalence of translated statements unproved. Rechecking
a proof in another logic cannot by itself close the JavaScript translation gap.
Anthropic describes both tools as research previews with known soundness issues.
