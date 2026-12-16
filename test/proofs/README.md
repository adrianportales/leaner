# Proof audit

Run `lake build` and then `node test/audit-proofs.mjs --json` at the repository
root. Omit `--json` for a summary. Missing tools, changed inputs, incomplete
coverage, replay errors, stale local modules or cleanup failures exit nonzero.
The negative controls run with `node --test test/proof-audit.test.mjs`. Set
`LEANER_REQUIRE_LEAN=1` to require the live Lean controls too.

The requested set covers 13 public example theorems and 50 public theorems in
their runtime and theorem libraries. Anonymous examples and private helpers
are not claim roots. The report lists transitive project dependencies including
private helpers. Axiom collection traverses the standard library too. The only
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The audit copies only the files pinned in `sources.json` to an empty directory.
It rebuilds with the pinned Lean release, compares all local project `.olean`
files against that rebuild and removes the copy. It elaborates the propositions
in `claims.mjs` without the example proof modules. `Check.lean` compares kernel
expressions without unfolding definitions. The comparison ignores binder names
and annotations. The report's `typeSha256` indexes Lean's rendered expression.
The digest plays no role in deciding whether two propositions match.

For a source update, review the changed definitions and any effects on the
claims before changing individual SHA-256 pins. Never refresh expectations
from the list of passing proofs. Include new public theorem requests explicitly.

The checker trusts the pinned toolchain, library and reviewed repository code.
It replays with the same Lean kernel. It provides no independent kernel check,
no sandbox for untrusted Lean and no evidence of translation correctness.
