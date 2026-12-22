# First work packages · ECMAScript on Lean 4

Implement [R0 and R1](09-roadmap.md) in order. Use [Test262](../test/test262/README.md) for conformance.

## R0 · Run a JavaScript file

See the [runner guide](../docs/runtime.md) and
[local verification record](../docs/superpowers/plans/2026-12-22-runtime.md).

### R0.1 · Freeze the observable behavior

**Owner** — Runtime maintainer. Check in a UTF-8 fixture containing exactly
`console.log(1 + 2 * 3);` followed by LF. Specify stdout as `7\n`, empty
stderr and exit status 0. Add independent expected outputs for parentheses
(`9` for `(1 + 2) * 3`) and two statements in source order. Require nonzero
status, a source location and empty stdout for a syntax error after a valid
statement. Report unsupported syntax separately from malformed input.

### R0.2 · Parse source in Lean

**Owner** — Syntax maintainer. Add a Lean parser with source spans and a
Script entry point. Initially accept ASCII whitespace, small unsigned decimal
integer literals, parentheses, addition, multiplication and semicolon-terminated
calls to `console.log` with one expression argument. Document the literal
bounds. Require complete input consumption. Test precedence, missing delimiters,
invalid bytes and trailing tokens. Reject unsupported constructs before execution.

### R0.3 · Evaluate against a pure host model

**Owner** — Semantics maintainer. Reuse the existing ECMAScript Number operations
after checking their input and rounding contracts. Evaluate expressions in order,
represent the console binding explicitly and collect output events. Test the
result and trace without IO. Distinguish a runtime throw from an exhausted
execution budget. Document the supported number formatting range.

### R0.4 · Ship the first executable

**Owner** — CLI maintainer. Add a Lake executable and implement
`lemma run hello.js`. Read the source once, parse the whole script, then
execute it and render console events. Test missing files, malformed input and
successful runs in a clean environment with only the packaged runtime and
required system libraries. Record platform, revision, artifact digest and
observed output. Keep the library usable without the CLI.

## R1 · Check a proof about the same script

Run `make proof` to [replay the example](../docs/runtime.md#check-the-example-proof).
The [runtime checkpoint](../docs/superpowers/plans/2026-12-22-runtime.md)
separates the model proof, CLI observations and Test262 results.

### R1.1 · Generate and replay a concrete proof

**Owner** — Proof maintainer. Generate a Lean declaration from the fixture bytes
and an independently supplied expected trace. Use the R0 parser and evaluator
to prove successful parsing, normal completion and exactly one console event
carrying `7`. Prove a reusable lemma connecting successful bounded execution
to the execution relation. Check the result with Lean and audit its axioms.
Fail the check for an omitted theorem, a changed expected event or a source
change from `3` to `4` under the original expectation. Reject stale evidence
even when a source edit preserves the result.

### R1.2 · Publish reproducible evidence

**Owner** — Reviewer. Replay R0 and R1 from a clean checkout. Record the
fixture digest, Lean version, exact proposition, assumptions, commands and
outcomes. List conformance gaps and unresolved proof obligations. Keep the
native CLI observations separate from the theorem about the Lean model.
