# Test262 in lemma

Run `make test262` for the primary language checks or `make test` to include
local regression tests. CI runs the same checks. Node 22 orchestrates the tests.
Only the native lemma executable runs the upstream scripts.

## Raw scripts

The [hashbang directory](https://github.com/tc39/test262/tree/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/comments/hashbang)
is vendored unchanged under [upstream](upstream/) with the [license](upstream/LICENSE).
The [driver](raw.mjs) checks every SHA-256 before selection. It runs nine raw
Script cases in separate processes, without injecting a harness or rewriting
the input. Four must complete silently. Five require a parse-time SyntaxError
with empty stdout. Unsupported diagnostics, timeouts and crashes fail these checks.

Twenty cases are skipped for unsupported syntax, modules or harness dependencies.
Other directories are outside this inventory. To check the same cases against
a local checkout of the pinned revision, set `TEST262_ROOT` to its root and run
`make test262`. An absent or changed file fails the run.

Extend the inventory from a specific upstream revision, preserving exact bytes,
licenses and relative paths. Review flags, includes, variants and expected phase
before enabling cases. Keep unsupported variants visible. A new language feature
should include an upstream case where available and a local regression for any
host observation that the upstream test leaves unspecified.

## Operation checks

The [notice](NOTICE.txt) covers existing reduced fixtures from the same pin.
These checks construct Lean inputs from digest-checked tables. They do not
count as passing complete JavaScript files.

- [BigInt](bigint-sources.json) covers 1,450 assertions from 22 files, including
  12 RangeErrors and 152 mixed Number comparisons.
- [Division](division.json) covers 23 checks in S11.5.2 T4, T8, T9 and T10
  with 32 observations including zero signs, grouping and reciprocals.
- [Conversions](conversions.json) covers 55 numeric rows from
  `harness/byteConversionValues.js` for Int32 and Uint32, plus a separate
  undefined row.

The tests require the Lean evaluator and kernel checks to succeed. Node supplies
additional reference observations for division and conversions.
