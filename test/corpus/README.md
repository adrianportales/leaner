# W03 seed inventory

Run `node test/corpus/inventory.mjs` to print the CaseRecords, selection
SHA-256 and outstanding variants. Run
`node --test test/corpus.test.mjs test/corpus-cache.test.mjs test/corpus-dependencies.test.mjs` to exercise
the controls offline. The inventory command reports data.
Its successful exit says nothing about test execution.

[SU-02 through SU-08](../../specs/07-external-suites.md) supply the development
seeds. The conformance owner recorded SHA-256 of exact files from the GitHub
contents API at each repository revision in `sources.json`, checking Git blob
IDs before hashing. The harness and baseline paths use that same pin.
No source files are redistributed here.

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

## Check a separately supplied cache

For each entry in [sources.json](sources.json), place the raw Git blob at
`<cache>/<repository>/<revision>/<path>`. Keep both parts of the repository
name and the full commit ID. For example, the Test262 license belongs at
`target/corpus-cache/tc39/test262/61dc4de40b466df629a796773055b825e7a9e8fe/LICENSE`.
Preserve the original bytes, including any BOM and line endings. Keep the
cache outside tracked files. Neither the verifier nor the tests fetch data.

```sh
node test/corpus/verify-cache.mjs target/corpus-cache
```

The command reads only the locked paths and writes a deterministic JSON
`CorpusCacheReport` to stdout. It checks 24 distinct files, including the
three licenses, harnesses, fixtures and compiler baselines. The report ties
each case's recorded notice, license and ordered dependencies to its original
repository and revision. Review the notice text and metadata separately.

Exit 0 means all locked SHA-256 values match (`verified`). Exit 1 means
`blocked` for missing files alone or `failed` for any mismatched, unreadable,
oversized or invalid entry. Check `files` for each status and `cases` for
affected inputs, including shared dependencies. The `execution` section
remains blocked with all 15 variants missing even for a verified cache.

Supply a stable, read-only directory under a trusted parent. The verifier
rejects links from the cache root down, nonregular files, multiple hard links
and files over 1 MiB. It ignores unrelated files. It cannot prevent another
process replacing paths during verification. It never loads cached code.

## Recheck the reviewed dependencies

```sh
node test/corpus/dependencies.mjs target/corpus-cache
```

The [review](dependencies.mjs) checks the same 24 files and inspects only
the bytes that matched their hashes. Exit 0 means the documented observations
still hold for this selection. Missing files block review. Changed files,
selection or metadata fail it. Either case exits 1. The checks use exact
line patterns for these pins. New seeds need independent review.

| Reviewed input | Evidence and remaining work |
| --- | --- |
| Test262 | All six runnable sources have their fixture and harness files. None declares additional includes, locale or features. The four division scripts and async Promise case each require sloppy and strict runs. The circular module runs once. Its line 30 and the fixture's line 4 re-export from each other. Resolution must raise `SyntaxError` before evaluation. |
| Harness | Load `assert.js` and `sta.js` in order. The latter provides `Test262Error` and `$DONOTEVALUATE`. The Promise case also needs `doneprintHandle.js`, whose `$DONE` uses host `print`. The host, realm and completion protocol still need qualification. The conversion table has no runnable variant. |
| TypeScript | The three sources and baseline pairs are present. Missing dependencies include the imports under `./_namespaces/` in `compilerRunner.ts` lines 12–16 and `harnessIO.ts` lines 4–15, the `diff` package and `built/local/lib.es5.d.ts` read at line 245. Lock the actual build and library closure before replay. |
| Node | `test-path-join.js` requires `../common`, `assert` and `path`. The pinned `test/common/index.js` in turn requires the unpinned `./tmpdir` at line 37. Its resolution, transitive inputs and exact Node 22.13.0 host remain open. |

The Test262 headers credit Sputnik (2009) on division tests and V8 (2016)
on the table, module pair and Promise case. The harness credits Ecma
International (2012 on startup, 2017 on assertions and completion). All
reference the BSD notice. Retain the TypeScript repository's Apache 2.0
license and Node's component notices, including the Joyent and contributor
header on `test/common/index.js`. This inventory grants no approval to
execute or redistribute inputs. All 15 upstream variants remain missing.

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

Use only the repository's benign controls. The Node process alone cannot
enforce OS isolation, network denial, total process memory limits or race-free
snapshots. The [local isolation probes](../../docs/baseline.md#check-isolation-with-synthetic-inputs)
exercise disposable containers with fixed synthetic inputs. External JS,
packages and Lean submissions remain blocked pending qualification under
[QA-06](../../specs/08-qualification.md).
