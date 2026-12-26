# lemmajs

lemmajs is an experimental JavaScript runtime written in Lean 4. You can run
scripts with the `lemma` CLI and prove properties of their behavior in Lean.
Both use the same [parser and evaluator](Lemma.lean).

The runtime supports a small [subset of JavaScript](docs/runtime.md#accepted-language).
You can use integer arithmetic with `+` and `*`, string concatenation, Boolean
negation, block-scoped `let` and `const`, destructuring, compound assignment,
`if`/`else`, strict directives, and functions with zero or one parameter.
[Exception handling](docs/runtime.md#strict-mode-and-errors) includes
`try`/`catch`/`finally`, rethrows and custom error constructors.
[Classes](examples/runtime/classes.js) support constructors, `super()`,
public and private fields, accessors, instance and static methods, and static
blocks. [Private counter](examples/runtime/private-counter.js) uses a class
expression with a computed method name. [Team score](examples/runtime/score.js)
combines private methods and accessors with writes through `super`.
[Property descriptors](examples/runtime/descriptors.js) shows how a detached
method updates a non-extensible object before it is frozen.
[Arrays](examples/runtime/arrays.js) shows how aliases share mutations and
how a descriptor getter can supply the value at a new index.
[Array species](examples/runtime/species.js) combines an Array subclass with
a function expression that captures a local variable. It uses `Symbol.species`
to choose the result type of `map`.
Loops and imports are still unsupported.

## Run a script

With the [pinned Lean toolchain](lean-toolchain) and Lake on your PATH,
build the CLI and run [hello.js](examples/runtime/hello.js) from the repository root.

```sh
lake build lemma
.lake/build/bin/lemma run examples/runtime/hello.js
```

The script prints `7` because multiplication takes precedence over addition.

```js
console.log(1 + 2 * 3);
```

Try [flip.js](examples/runtime/flip.js) to see nested function calls.

```sh
.lake/build/bin/lemma run examples/runtime/flip.js
```

It prints `false` and then `true` on separate lines. For an early return,
run [choose.js](examples/runtime/choose.js) with the same command. It prints
`hello` for a nonempty string and `fallback` for zero.

[announce.js](examples/runtime/announce.js) calls a function that logs a
message and then reaches the end of its body. The outer `console.log`
prints the return value, `undefined`, after the message.

```sh
.lake/build/bin/lemma run examples/runtime/announce.js
```

[bindings.js](examples/runtime/bindings.js) shows how a function reads and
updates script-level variables. The block prints its own `price` of 3.
The function uses the outer `price` of 7, so the final total is 14.

```sh
.lake/build/bin/lemma run examples/runtime/bindings.js
```

[patterns.js](examples/runtime/patterns.js) extracts a price and quantities
from a function argument. It uses a default fee of 1 and prints `19`.

```sh
.lake/build/bin/lemma run examples/runtime/patterns.js
```

Once built, the native executable runs without Lean, Lake, or a separate
JavaScript engine.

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
report as the **test262-coverage** artifact. The graph groups variants by
feature. A test can cover several features, but the overall pass rate counts
each variant once. Unsupported includes missing host and harness support.

![Test262 pass, fail and unsupported counts by feature](test/test262/coverage.svg)

`make test` also checks reduced operation fixtures, the isolated CLI, Lean
examples and proof replay.

See the [architecture and code map](docs/architecture.md), [roadmap](specs/09-roadmap.md) and [work packages](specs/10-first-work-packages.md).
