# lemma

A standalone ECMAScript runtime in Lean 4. The executable reads a JavaScript
file, parses it in Lean, evaluates it on a pure machine and writes console output.

## Run a script

With Lean and Lake from [lean-toolchain](lean-toolchain) on PATH, run

```sh
lake build
.lake/build/bin/lemma run examples/runtime/hello.js
```

The script prints `7`. The binary runs without a separate JS engine or build tools.

The [current grammar](docs/runtime.md) supports small decimal integers, addition,
multiplication, grouping, console output, empty statements and blocks, comments
and a leading hashbang. The CLI rejects unsupported syntax and unsafe output.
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
The CLI tests check the actual output bytes separately.

## Test

[Test262](test/test262/README.md) is the primary conformance suite.
Use Node 22 and Make for the test driver. No package installation is needed.

```sh
make test262
make test
```

The second command also checks Lean examples, isolated CLI behavior and proof replay.
Only a small pinned selection of Test262 runs today. The suite reports raw
scripts separately from individual operations tested against the Lean models.

See the [architecture and code map](docs/architecture.md), [roadmap](specs/09-roadmap.md) and [work packages](specs/10-first-work-packages.md).
