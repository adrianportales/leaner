# Pure M0 capability register

[ProfileRecord](profile.json) fixes the first candidate and the bootstrap matrix.
[ClaimRecord](../../tests/claims/claim.json) requests exact agreement between the
behaviors of those JS bytes and the generated Lean definition under that profile.
The claim digest binds the assumptions, entry, target and proposition along with
the SHA-256 digests of the source, JS and profile. Changes require fresh review.

## Compatibility surface at aa23c60

This register groups the existing language gates by rule family. The two
dispositions in each row are **translate** and **refuse**. These are expected
outcomes for regression testing. W01 records actual runs, tool identities,
diagnostic positions, skips and blockers. The language contract is
[restricted pure data](../../docs/semantics.md), including successful prior
initialization, a well-formed input relation and return-value observations only.
Each row inherits the profile's version matrix. None is qualified for release.

| ID | Translate | Refuse | Owner and regression |
| --- | --- | --- | --- |
| TS01 | Strict virtual module, exported declarations, type aliases, ordinary comments | Imports, references, suppressions, type errors, ambient declarations, excessive nesting | Front end · [directives](../../test/directives.test.mjs), [compiler](../../tests/compiler.rs) |
| TS02 | Named functions, top-level arrow constants, exact direct calls, ordered constant initialization | Module mutation, top-level calls, cycles, premature reads, async, overloads, generics, default arguments | Front end · [module](../../test/compiler.test.mjs), [order](../../tests/compiler.rs) |
| TS03 | Finite numeric const enums and named reads in JS mode | Other modes, runtime, merged, ambient, nested, mixed, nonfinite, asserted, computed or optional access, enum types | Front end · [enums](../../test/enum.test.mjs) |
| V01 | Booleans, negation, short-circuit logic, same-type strict scalar equality | Truthiness, coercive equality, unsafe types, assertions | Semantics · [compiler](../../test/compiler.test.mjs), [claim](../../test/claims.test.mjs) |
| V02 | Exact bigint literals, negation, addition, subtraction, multiplication, comparisons | Division, remainder, bitwise operations, exponentiation, mixed types | Semantics · [differential](../../test/differential.test.mjs), [numeric](../../test/number-compiler.test.mjs) |
| V03 | Well-formed strings, concatenation and equality | Unpaired surrogates, ordering, indexing, mixed concatenation | Semantics · [compiler](../../test/compiler.test.mjs) |
| N01 | Binary64 literals, constants, arithmetic, comparisons and selected numeric predicates per [numbers](../../docs/numbers.md) | Implicit conversions, dynamic built-ins, parsing, exponentiation, unsupported math | Runtime · [compiler](../../test/number-compiler.test.mjs), [pairs](../../test/number-differential.test.mjs) |
| N02 | Binary64 bitwise operators, shifts and corresponding updates | Other numeric modes or mixed operand types | Runtime · [bitwise](../../test/number-bitwise.test.mjs), [compiler](../../test/number-compiler.test.mjs) |
| N03 | Int approximation under safe-intermediate and zero assumptions, reject mode for number-free inputs | Unsafe, fractional or exponent literals in int mode, number operations in reject mode | Runtime · [modes](../../tests/compiler.rs), [counterexample](../../test/differential.test.mjs) |
| D01 | Named immutable data records, construction, shorthand and projection | Reference equality, widening, mutation, optional fields, prototype setter, cyclic records | Semantics · [compiler](../../test/compiler.test.mjs), [bindings](../../test/proofs.test.mjs) |
| D02 | Dense array literals, readonly arrays, length and standard iteration | Indexing, early exit from a fold, unsupported loops | Semantics · [compiler](../../test/compiler.test.mjs), [quota](../../test/quota.test.mjs) |
| C01 | Local const and let, assignments, branch continuations, conditional returns and nested single-accumulator folds | Non-boolean conditions, exceptions, unreachable effects, missing returns | Semantics · [compiler](../../test/compiler.test.mjs), [folds](../../test/proofs.test.mjs) |
| IO01 | Library and CLI, UTF-8 files and stdin, named Lean namespaces, freshness and optional verification | Invalid namespace, usage, encoding, file aliases, stale outputs and verifier failures | Release · [CLI](../../test/cli.test.mjs), [filesystem](../../tests/cli.rs) |

The ceiling for each translating row is comparison. A refusal establishes
diagnostic behavior only. Getters, proxies, sparse arrays and concurrent
mutation are outside the caller relation. Translation does not check them.
The separate [quota](../../examples/Proofs.lean), [numbers](../../examples/NumberProofs.lean)
and [VS Code](../../examples/vscode/VSCodeProofs.lean) roots can reach
generated-definition proof status only for their own propositions under W04.

## First certificate boundary

Each initial clause row in the profile refers to an anchor in
[ECMA-262 2025](https://262.ecma-international.org/16.0/). Dependencies give
the order of checks for this experiment. The semantics team owns all ten.
Their common status is specified in prose, executable as a trusted fixture
comparison, no formal correspondence, no qualification. External suite
coverage and all clauses beyond this slice remain open.

Run `node --test test/claims.test.mjs` after installing dependencies and
building the CLI. The test compares a pinned single-file TypeScript emit to
[reviewed JS](../../tests/claims/Boolean.js) before running only those bytes
under Node. The compatibility adapter itself disables emit. A literal form
check excludes writes, external calls and extra statements. There is no
general effect observer. A captured mutable cell fails the language gate,
a non-boolean argument violates the caller relation and a different entry
invalidates the claim.

Each check can pass, fail, skip or be blocked. Set `LEANER_REQUIRE_LEAN=1`
to require the separate Lean samples. Even when both comparisons and
elaboration pass, the requested translation remains blocked. W09–W11 still
need the byte witness, independent operational semantics and checked
translation. Deployment, source erasure and a full clause inventory are open.

## M0 severity policy

Record the check outcome separately from the severity of any finding. A
negative control passes only when it detects the intended fault in the
expected phase. A worker crash cannot satisfy an expected resolution error.

| Severity | Examples | Action |
| --- | --- | --- |
| Critical | Wrong answer on an admitted input, audit accepts an unapproved axiom, package hook runs during capture | Stop the affected path immediately. Trace dependent claims and suspend affected attestations if false certification is suspected. Require a regression, reproof where applicable and independent replay. |
| Blocking | Missing Lean in a required run, empty selection, stale fixture caught by the checker, missing upstream mode | Report the failure or gap. Block the affected baseline or claim until its required checks pass. A verified cache leaves unexecuted variants missing. |
| Advisory | Optional Linux memory sample unavailable or incomplete | Record the limitation and withhold any metric it cannot support. Required checks still apply. |

Keep the first witness, revision, digests and retry history. The owner of the
affected row reproduces the discrepancy in a clean worker. Review expectation
changes independently. Count every applicable variant once, including skips,
timeouts and quarantines. Any required variant without a pass blocks
qualification under [SU-03 and SU-11](../07-external-suites.md) and
[QA-08 and QA-09](../08-qualification.md).
