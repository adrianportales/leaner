# Optional 1,024-file Test262 survey

Use this survey to find regressions beyond the [64-file replay](README.md).
It runs 768 additional runtime tests and checks 256 parse or early errors.
The two selections have no files in common except harness and license
dependencies. The survey is deliberately outside the default test suite.

The default invocation below retains the strict-module adaptation for
comparison. To run both script modes and modules, use the
[script and module replay](goals.md).

## Run offline

Start with the [same archive and builds](README.md#prepare-an-offline-cache).
Keep the original `target/test262.tar.gz` from the download step, or
copy that archive from an offline host. No extraction is needed. Install
the project dependencies and build the CLI and Lean runtime as in the
[64-file instructions](README.md#run-the-selection). The commands below
require no network. Run them from the repository root.

```sh
node test/test262/heap/broad.mjs --plan > target/test262-plan.json
node test/test262/heap/broad.mjs > target/test262-survey.json
```

Use the optional archive path followed by `syntax`, `runtime`, a group
from the plan or an exact test path to narrow the run. For example,

```sh
node test/test262/heap/broad.mjs target/test262.tar.gz syntax
node test/test262/heap/broad.mjs target/test262.tar.gz proxy
node test/test262/heap/broad.mjs target/test262.tar.gz test/built-ins/Proxy/revocable/revoke.js
node --test test/test262-heap*.test.mjs
```

A full survey can take over an hour. Progress goes to a terminal on
standard error. Save standard output even when the process exits nonzero.
A mismatch, unsupported construct, exhausted run or blocked check gives
exit code 1. Invalid arguments or an empty selection give code 2.

## Reproduce the selection

The [archive reader](archive.mjs) checks the compressed size and SHA-256
before decoding anything. It recognizes only the pinned GitHub codeload
archive. It reads the members in memory, checks the repository's Test262
pins and never writes paths from the archive. Keep the original license
and copyright notices with the files.

The [sampler](survey.mjs) applies its rules before invoking the compiler
or Lean. It first counts excluded files, then ranks eligible paths by
SHA-256 of a fixed seed and the exact path. Within each group it samples
one file per directory before taking a second, and so on. A further digest
locks all selected paths, modes, metadata, file hashes and harness inputs.
`--plan` checks this lock and lists the full inventory and selected files.
The inventory counts files. The report's `results` counts variants.

| Evidence | Module | Strict only | Ordinary script in strict mode | Total |
| --- | ---: | ---: | ---: | ---: |
| Runtime | 11 | 21 | 736 | 768 |
| Parse or early SyntaxError | 32 | 20 | 204 | 256 |

The sampler draws from `test/built-ins` and `test/language`, with a
4,096-byte source cap and a small allowlist of ordered harness includes.
It checks simple one-line metadata lists at the pinned revision. It omits
async tests, non-strict-only tests, raw files, fixtures, staging, ECMA-402,
Annex B, most host features and resolution or runtime negatives. The
feature filter uses the archive's standard language feature list with
additional exclusions. The sample need not match a single ECMA-262 edition.

## Read the evidence

Runtime tests use the [completion marker and controls](README.md#interpret-the-report).
Each input retains the complete original harnesses and test body. Strict
scripts receive an initial `"use strict";` line. The compiler emits one
Lean program per case. Lean checks up to four programs at a time under
distinct outer namespaces with a shared import. Every evaluation starts
from a fresh heap. The driver requires a complete, ordered stream of
indexed results and a clean process exit. A timeout or malformed batch
cannot produce a pass. Retry the exact test path to isolate a batch issue.

Negative tests receive only the test file and, for scripts, the strict
directive. They never reach Lean. A pass requires one `JS_SYNTAX` diagnostic
from the CLI for that input and no generated output. The parser groups
syntax and early errors together. This check does not distinguish the
reason for rejection. The survey uses positive and negative controls
to detect both blanket rejection and blanket acceptance.

The report separates `syntax` from `runtime`, lists 940 non-strict
variants as `skipped` on a complete run and excludes controls from all
totals. A missing or unverified archive blocks the survey before any tests
run. Node supervises tools and never evaluates the Test262 JavaScript.

### Interpreting disagreements

Under the [upstream execution rules](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/INTERPRETING.md)
ordinary scripts need global scope. This compiler accepts strict modules.
Module bindings and the local harness can affect results. In particular,
five selected scripts use global `this`, including
`test/built-ins/Reflect/prop-desc.js`. Two use `await` as a binding,
including `static-init-await-reference-normal.js`. The survey keeps
these cases and reports the actual outcome. Investigate each disagreement
before attributing it to the compiler. The results are bounded regression
evidence and cannot establish full Test262 compliance or prove translation
correctness.
