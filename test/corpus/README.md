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

## Reconstruct the three TypeScript baselines as data

```sh
node --test test/typescript-baselines.test.mjs
node test/corpus/typescript-baselines.mjs target/corpus-cache
```

The tests use synthetic data. The [review](typescript-baselines.mjs)
accepts an optional cache directory, defaulting to `target/corpus-cache`.
It verifies the entire selection before inspecting the three locked
[SU-04](../../specs/07-external-suites.md#su-04--reconstruct-typescript-compiler-cases)
pairs in memory. It never imports or runs cached code or invokes a compiler.
Missing inputs alone give `blocked`. A mismatch or unsupported layout gives
`failed`. Both exit 1. Exit 0 and `verified` cover static reconstruction
only. The upstream runner remains blocked by the gaps above, with all 15
variants still missing.

At the pinned revision, each case has one script root named by its
basename. The harness removes the leading option line when present and
joins input lines with LF, preserving the final LF in `constEnums.ts`.
The JS wrappers embed that exact text before the CRLF output. These rules
come from `compilerRunner.ts` lines 225–255 and `harnessIO.ts` lines
387–433, 535–712, 966–1059 and 1308–1388. They apply only to these pins.

| Seed | Reconstructed input bytes | Observation |
| --- | ---: | --- |
| `preserveConstEnums` | 46 | Preservation enabled. The 115-byte JS payload writes twice to reverse key 1. |
| `constEnumErrors` | 607 | ES5 library. All 16 errors agree with the annotated source, including TS2651 on line 12 and TS2476 on lines 22, 24 and 25. |
| `constEnums` | 3070 | Default harness settings. The 2103-byte JS payload has 38 inlined switch labels and one escaped comment terminator. |

The report includes the raw source and baseline SHA-256 values from
[sources.json](sources.json) and separate digests for each virtual input
and extracted output. The diagnostic digest covers the UTF-8
`JSON.stringify` array of ordered `{row,col,code,message,start,length}`
records. Rows and columns are one-based. Starts are zero-based and spans
count UTF-16 units in the virtual input. The report omits message and
source text. The verified JSON on stdout, including the final LF, has
SHA-256 `1e9e2a225c4d0a87f426f2545207312a994420632091e65ab25b8ee75676f851`.

## Compare the TypeScript compiler outputs

```sh
npm ci --ignore-scripts
node --test test/typescript-baselines.test.mjs test/typescript-controls.test.mjs
node test/corpus/typescript-controls.mjs target/corpus-cache
```

The [compile-only comparison](typescript-controls.mjs) first requires the
complete static review above. The [worker](typescript-worker.mjs) accepts
only the three pinned virtual inputs or a fixed synthetic test. It checks
the installed TypeScript 5.9.3 compiler, metadata, ES5 and decorator library
digests before importing the compiler. The package's Git revision matches
the source and baseline pins. Each pass starts a fresh Node process with
a private working directory, empty environment, explicit read permissions,
no addons and limits of 60 seconds, 256 MiB of V8 old space and 256 KiB of
output per stream. The cache directory is never passed to the compiler.
These limits do not qualify the process to run untrusted JS.

1. A separate TypeScript CompilerHost uses the virtual script roots, ES5
   target, ES5 library, CRLF and the reviewed directives. Both extracted
   JS payloads must match byte for byte. All 16 errors must match the
   ordered message and span digest. Only then can the project runs start.
2. The same independent host compiles five variants using the strict
   project options. A separate process runs the [W06 harness](../project/harness.mjs).
   Compare options, every diagnostic including its phase and message
   digest, the emit decision and the ordered path, size and digest of each
   JS file, declaration and map. Source files and outputs stay in memory.
3. The preservation switch changes JS and request identity for one
   snapshot. The error case emits four files under the standard policy.
   The deny policy emits none and repeats the 16 semantic errors in the
   emit phase. Both remain blocked. For `constEnums.ts` strict checking
   adds TS2366 at 158:27. A stock-only trial disabling `strictNullChecks`
   removes that error without changing the four writes. W06 stays strict.

Exit 0 and `matched` cover only these compiler comparisons. Exit 1 carries
`blocked` or `failed`. Full upstream execution remains blocked. The
worker neither imports the original runner nor executes emitted code.
It makes no claim about Pure translation or the runtime behavior of the
three inputs.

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
