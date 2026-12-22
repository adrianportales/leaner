# lemmajs

A standalone ECMAScript runtime in Lean 4. The `lemma` executable reads a JavaScript
file, parses it in Lean, evaluates it on a pure machine and writes console output.

## Run a script

With Lean and Lake from [lean-toolchain](lean-toolchain) on PATH, run

```sh
lake build
.lake/build/bin/lemma run examples/runtime/hello.js
```

The script prints `7`. The binary runs without a separate JS engine or build tools.

The [current grammar](docs/runtime.md) supports small decimal integers, addition,
multiplication, grouping, quoted strings, concatenation, Booleans, negation
and direct calls to one-parameter functions. Try `lemma run examples/runtime/flip.js` for nested calls.
The parser also accepts empty statements and blocks, comments and a leading
hashbang. The CLI rejects unsupported syntax and unsafe output.
The [Lean library](Lemma.lean) exposes the same parser and pure evaluator for
reasoning about scripts. Other [language models](Lemma/Source/) cover operations
that the file runner cannot yet parse.

## Check the example proof

```sh
make proof
```

This checks that the exact [script](examples/runtime/hello.js) parses and
finishes normally in the Lean model with one console event carrying
`7`. The [proof replay](docs/runtime.md#check-the-example-proof) compares
the generated statement with a separate expectation and audits its axioms.
Lean also checks that [flip](examples/runtime/flip.js) negates each Boolean
and that a second call restores the input. The CLI tests check the actual output bytes separately.

## Test

[Test262](test/test262/README.md) is the primary conformance suite. The
[official tc39/test262 repository](https://github.com/tc39/test262) is a
pinned submodule. Use Python 3.10+ with PyYAML for the report, and Node 22
for the additional regression tests.

```sh
git submodule update --init --depth 1 vendor/test262
python3 -m pip install PyYAML==6.0.2
make test262
```

Open `coverage/test262/index.html` to search the complete inventory, inspect
individual outcomes and compare recorded revisions. CI publishes the same
report as the **test262-coverage** artifact. The graph below shows the latest
reviewed baseline. The pass percentage uses every required variant, including
those blocked by missing host or harness support.

![Test262 progress and current blockers](test/test262/coverage.svg)

`make test` also checks reduced operation fixtures, the isolated CLI, Lean
examples and proof replay.

See the [architecture and code map](docs/architecture.md), [roadmap](specs/09-roadmap.md) and [work packages](specs/10-first-work-packages.md).
