# Replay Test262 in script and module modes

The optional `--script` switch on [the survey](broad.md) selects the
ECMAScript parse goal for each file. This includes the ordinary
non-strict variants skipped by the module-only replay.

## Run offline

Use the [same builds and pinned archive](broad.md#run-offline). The
examples use an intact `target/test262.tar.gz`. They require no extraction,
downloads or evaluator in Node.

```sh
node test/test262/heap/broad.mjs --script --plan > target/goal-plan.json
node test/test262/heap/broad.mjs --script target/test262.tar.gz syntax > target/goal-syntax.json
node test/test262/heap/broad.mjs --script target/test262.tar.gz original > target/goal-original.json
node test/test262/heap/broad.mjs --script > target/goal-survey.json
```

The default selection and `original` have disjoint test files. The
counts below describe inputs before running any checks.

| Selection | Files | Modules | Strict scripts | Non-strict scripts | Variants |
| --- | ---: | ---: | ---: | ---: | ---: |
| `original` | 64 | 5 | 59 | 58 | 122 |
| Survey `runtime` | 768 | 11 | 757 | 736 | 1,504 |
| Survey `syntax` | 256 | 32 | 224 | 204 | 460 |
| Complete survey | 1,024 | 43 | 981 | 940 | 1,964 |

Pass an archive path followed by one or more group names or exact paths
to run a subset. Keep each invocation within one selection. For example,

```sh
node test/test262/heap/broad.mjs --script target/test262.tar.gz map set
node test/test262/heap/broad.mjs --script --isolated target/test262.tar.gz test/built-ins/Reflect/prop-desc.js
```

Use `--plan` to inspect the selection before execution. For a short
offline check without the archive or compiler, run
`node --test test/test262-heap*.test.mjs`.

### Optional host clock

By default the heap receives no clock samples. For the survey only,
`--epoch-clock` supplies **one** timestamp of zero milliseconds since
the Unix epoch per runtime variant. This lets tests such as the
`Date.prototype.getUTCDate` constructor check obtain a valid date.
A second clock read in the same world still blocks. The plan and report
record `"host": { "clock": [0] }` when this option is active. Both
runtime controls check that each fresh world returns the requested time.
The option cannot be used with the original 64 files.

```sh
node test/test262/heap/broad.mjs --script --epoch-clock target/test262.tar.gz date-json
```

## Execution and results

The driver follows the [mode flags](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/INTERPRETING.md)
for the pinned sample. A module runs once. A script runs once with an
initial `"use strict";` line and, unless marked `onlyStrict`, once without
the prefix. Each compiler invocation receives the complete original test
bytes. Syntax negatives receive no harness and never reach Lean.
Positive and negative syntax controls check goal-sensitive grammar
including `await` bindings and `with` statements.

For runtime tests the driver prepends the complete assertion, startup
and ordered include files. A script gets a final `true;` expression.
The observer checks its statement completion via `Generated.ts_init`.
A module uses the original [export marker](README.md#interpret-the-report).
The control tests check top-level and function receivers, global
declarations, assertions, exception identity and fresh global state.
A control failure blocks the corresponding phase and mode.

Save the JSON report even on a nonzero exit. A successful replay needs
every selected variant to pass. `completeFiles` counts files where all
required variants passed. `counts`, `runtime` and `syntax` count variants
using the [same outcome categories](README.md#interpret-the-report).
The report retains input and emitted-file digests, batch membership and
control outcomes. Missing or altered archives block the whole run.

## Review a saved report

Use the original archive, scopes and host options again with
`--review REPORT`. The [reviewer](review.mjs) runs without a built CLI,
Lean installation or network connection. For example, review the syntax
report above or compare two complete surveys saved separately.

```sh
node test/test262/heap/broad.mjs --script --review target/goal-syntax.json target/test262.tar.gz syntax
node test/test262/heap/broad.mjs --script --review target/goal-survey.json
node test/test262/heap/broad.mjs --script --epoch-clock --review target/goal-epoch.json
```

The last command expects a separate report from
`node test/test262/heap/broad.mjs --script --epoch-clock > target/goal-epoch.json`.
Repeat `--isolated` for an isolated run. Review accepts the original UTF-8
output with its final LF in a regular file up to 16 MiB. Keep the files
stable during review. A report cannot select archive files or commands.

Review reconstructs the selection, required variants, harness input and
control bytes. It checks the recorded host, limits, phase evidence, batch
indexes, sharing checks, outcome counts and complete files. Only complete
reports with passing controls can give a summary. Exit 0 requires every
requested variant to have passed. A consistent report with outstanding
variants returns exit 1. The `outstanding` array gives each affected path,
mode, status and reason. Missing files, failed controls, malformed evidence
and inconsistent totals also give exit 1. Invalid options, including
combining `--plan` and `--review`, give exit 2.

`reportSha256` identifies the exact saved bytes. Check it against a
separately recorded digest. `casesSha256` covers the ordered path, mode,
source and assembled input digests, generated program digest and syntax
diagnostic for each case. It excludes controls, batch wrappers, the host
clock and outcomes. Use it to compare compilation observations across host
settings. Inspect counts and reasons separately. Review does not rerun the
compiler or Lean, authenticate the report or establish that the recorded
outputs and outcomes were produced by a particular execution.

## Batching and limits

Within one mode the driver groups runtime cases by their ordered
includes. Lean evaluates at most six cases per process. Every program
has its own code array, source text and fresh initial heap. Byte-identical
closed function values in the same batch can reference a previous
declaration. The comparison includes strictness, source spans, closure
indices and every instruction. Only the generated declaration name may
differ. `sharedFunctions` counts these references. No values are cached
between processes.

When a control reuses function values, Lean also checks equality of its
complete program constant against an independently elaborated copy of
the original output. `checkedEquality` records a successful control check.
Use `--isolated` for single-program Lean processes with no sharing.
The per-process timeout and output cap, per-case heap step budget and
strict result ordering are the [survey's limits](broad.md#read-the-evidence).
Retry a batch failure in isolation to identify an individual culprit.

### Scope of the evidence

The available files, metadata and host restrictions are those of the
[locked selections](broad.md#reproduce-the-selection). The driver combines
harnesses and a test in one compilation unit. For a strict script the
directive covers the harnesses too. Test declarations can affect earlier
harness code, and modules use a local harness. These differences from
separate global harness evaluation can matter. The results support
regression testing within this setup. They cannot establish full Test262
conformance or a general proof of translation correctness.
