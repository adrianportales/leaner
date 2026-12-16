# W03 seed inventory

Run `node test/corpus/inventory.mjs` to print the CaseRecords, selection
SHA-256 and outstanding variants. Run `node --test test/corpus.test.mjs`
to exercise the controls offline. The inventory command reports data.
Its successful exit says nothing about test execution.

[SU-02 through SU-08](../../specs/07-external-suites.md) supply the development
seeds. The conformance owner recorded SHA-256 of exact files from the GitHub
contents API at each repository revision in `sources.json`, checking Git blob
IDs before hashing. For review, fetch each path at the full revision into a
separate cache. Check the SHA-256 over raw bytes without newline conversion,
then compare notices and metadata at the same revision. The harness and
baseline paths use that same pin. No source files are redistributed here.

All upstream modes listed here are required **reference controls** for
`pure-m0-v1`. No profile support follows from applicability. Count the host
tables together as one Node test. The conversion table is data. Keep the
23 division and 110 conversion observations separate on each planned derived
path. Numbered check lines are one-based and table indexes zero-based.
W08 owns extraction. Changing enum preservation will be a separate derived
experiment in M1. Never substitute it for the original compiler case.

M0 records direct dependencies. Archive custody, complete transitive closures,
runner and executed-byte digests, host configurations, licensing review and
execution approval remain open. Keep these lanes blocked until then. The
accounting self-tests use synthetic outcomes only. Unreported variants remain
missing even when the runner cannot support them.

## Selection and holdouts

Freeze membership, modes and expected outcomes before running. Review a change
to the selection digest separately from implementation changes. Keep failed and
unsupported candidates in the report. Unknown metadata blocks qualification.
For each release, an independent reviewer pre-registers a separate holdout of
whole projects with origins, pinned dependencies, entries and expected claims.
Exclude development projects, forks, reductions and shared test origins from
that pool. Record the manifest digest before the candidate build. Reveal and
run it only during qualification. Retain failures as regressions and replace
exposed holdouts through the same review. No holdout is registered in M0.

## Worker boundary

`test/workers/run.mjs` runs a fixed, trusted synthetic control in a fresh
Node process and private temporary directory, with an empty environment and
bounded time, output and V8 heap. The capture control checks the installed
TypeScript 5.9.3 compiler bytes before loading it. It parses only two regular
test files under a 64 KiB per-file limit. The execution controls receive
neither of those paths. Node permissions limit filesystem access and disable
child processes, worker threads and native addons. The observer tags numbers
and object identities in explicitly reported synchronous events. It cannot
discover unreported mutations or inspect an arbitrary object graph.

Use only the repository's benign controls. These checks do not enforce OS
isolation, network denial, total process memory limits or race-free snapshots.
No control needs network access. External JS, packages and Lean submissions
remain blocked pending separate disposable workers satisfying
[QA-06](../../specs/08-qualification.md).
