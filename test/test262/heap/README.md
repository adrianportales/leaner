# Whole Test262 files on the Lean heap

This optional development check sends 64 reviewed files through
`leaner --javascript --heap` and executes the generated Lean programs.
The [selection](selection.json) uses the
[repository's Test262 revision](https://github.com/tc39/test262/tree/61dc4de40b466df629a796773055b825e7a9e8fe).
It covers control flow, lexical bindings, modules, numeric and string
operations, arrays, collections, binary data, JSON, Date, RegExp, Proxy
and Reflect. The four division files also appear in the
[earlier expression comparisons](../README.md).

For a wider sample, the [optional offline survey](broad.md) uses the
same archive to check 768 more runtime files and 256 syntax errors.
The [script and module replay](goals.md) runs either selection with
the source modes specified by each test, including non-strict scripts.

## Prepare an offline cache

Use the existing [corpus cache layout](../../corpus/README.md).
For each line from `--paths`, put the file after its first directory
component in `CACHE/tc39/test262/61dc4de40b466df629a796773055b825e7a9e8fe/`.
Copy the original bytes from an offline checkout or archive. Keep the
[license](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/LICENSE)
and copyright notices with the files. Use regular files, preserve all
line endings and keep this tree stable during a replay.

These optional commands fetch a pinned archive and extract just the 70
selected files from the repository root on a system with GNU tar.

```sh
set -eu
revision=61dc4de40b466df629a796773055b825e7a9e8fe
out=target/corpus-cache/tc39/test262/$revision
mkdir -p "$out"
curl --fail --location "https://codeload.github.com/tc39/test262/tar.gz/$revision" -o target/test262.tar.gz
echo '4ef1fdd137c0d940239a45bd70e9f181bbdde4ee161854d4c3fcd216c28deecc  target/test262.tar.gz' | sha256sum --check -
node test/test262/heap/replay.mjs --paths > target/test262-files.txt
tar -xzf target/test262.tar.gz --strip-components=1 -C "$out" -T target/test262-files.txt
```

The runner checks the SHA-256 of each original script, the license,
`harness/assert.js`, `harness/sta.js` and every ordered include using
the [shared cache verifier](../../corpus/verify-cache.mjs). A changed
file or absent dependency blocks the affected cases. The runner never
downloads code or evaluates Test262 JavaScript in Node.

## Run the selection

Install the project dependencies and make the pinned Lean toolchain
available. Build once after compiler and runtime changes. All subsequent
replays work offline.

```sh
npm ci --ignore-scripts
cargo build --locked
lake build Leaner.Source.Heap
node test/test262/heap/replay.mjs > target/test262-heap.json
```

Supply a cache root and exact path to retry one test. The default unit
tests check the runner offline even on machines without a corpus.

```sh
node test/test262/heap/replay.mjs target/corpus-cache test/language/module-code/eval-this.js
node --test test/test262-heap.test.mjs
```

## Interpret the report

Two controls exercise signed zero, NaN, wrong exception constructors,
an uncaught throw and global isolation. Failed controls block all tests.
Every case uses fresh compiler and Lean processes. Its input contains the
complete original harnesses, ordered includes and original test, separated
by newlines and semicolons. One new exported constant follows the test.
The driver checks the emitted source digest and asks the heap machine to
initialize the generated module and read this completion marker.
Uncaught exceptions report a built-in error name when available.
For assertion errors, the driver reads a short excerpt of the object's
own message data property. It never calls a getter to report an error.

| Status | Meaning |
| --- | --- |
| `passed` | Clean Lean execution reached the expected result. |
| `failed` | Unexpected throw, wrong result, broken translation or malformed output. |
| `unsupported` | The compiler explicitly rejected an unsupported construct. |
| `blocked` | Missing or invalid input, failed control, unavailable tool, process limit or runtime model restriction. |
| `exhausted` | No final observation within 500,000 heap transitions. |
| `skipped` | The ordinary non-strict script variant is outside the strict-module driver. |

Each subprocess has a 180-second deadline and a 2 MiB output limit.
Only an exact pass for every selected module replay gives exit status
zero. The default denominator is 64 eligible replays. The JSON lists the
other 58 non-strict variants as skipped and excludes controls from totals.

### Scope of the result

The [Test262 execution rules](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/INTERPRETING.md)
require scripts to run as global code and harness bindings to live in the
global environment. This driver evaluates five module tests and the strict
variant of 59 scripts as ECMAScript modules with a local harness. One of
the scripts specifies `onlyStrict`. For scripts this changes top-level
`this`, declaration scope and some syntax rules. All dependencies and
metadata checks apply to the reviewed digests only. Raw, async, negative,
cross-realm, linked and host-dependent tests need other facilities.
Treat the counts as regression evidence for this adaptation. Full Test262
qualification and proofs of translation correctness remain separate.
