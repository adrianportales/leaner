# Test262 BigInt, numeric conversions and division

Run `npm run test:test262` with the project dependencies installed and
Lean and Lake on PATH. This offline comparison also runs during `npm test`.

## BigInt arithmetic and mixed ordering

The [BigInt tests](../test262-bigint.test.mjs) replay every assertion in
[22 pinned scripts](bigint-sources.json) under the Test262
[expressions directory](https://github.com/tc39/test262/tree/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/expressions).
The [snapshot](bigint.json) preserves source spelling, operand order,
duplicate checks and the expected result. An assertion's ID is its path
and one-based position in that file.

| Operation | Values on Node, machine and both front ends | RangeErrors on Node, machine and JavaScript front end |
| --- | ---: | ---: |
| Addition | 306 | 0 |
| Subtraction | 289 | 0 |
| Multiplication | 153 | 0 |
| Division | 256 | 4 |
| Remainder | 256 | 4 |
| Exponentiation, including zero to the zero power | 26 | 4 |
| BigInt and Number ordering, 38 per operator | 152 | 0 |
| Total | 1,438 | 12 |

Node evaluates the pinned expressions. The [local machine](../../Leaner/Source/Local.lean)
must finish with one return or the specified exception. The adapter encodes
Numbers by binary64 bits and reverses literal operands for `>` and `>=`.
The TypeScript front end translates the value expressions as constants.
The [JavaScript front end](../../docs/javascript.md) translates all 1,450
cases as strict functions, including all 12 expected RangeErrors.
The project replay checks the same rows after TypeScript project emit.
The machine and both JavaScript replays use five independent Lean
processes. Each checks up to 312 rows, preserving the global indices.
The evaluator runs the selected batches and the Lean kernel checks them
against the pinned expectations.
The Lean paths share the same integer operations and binary64 representation.

The TypeScript front end rejects each of the 12 throwing expressions before generating code.
The [pure subset](../../docs/semantics.md#operators-and-control-flow) admits
only nonzero literal divisors and unsigned literal exponents. The comparison
selection covers both operand orders, signed zeros, fractions, subnormals,
infinities, NaN and BigInts one unit either side of `Number.MAX_VALUE`.
Lean also proves that eight generated ordering functions agree with the
[machine operators](../../Leaner/Source/Operators.lean) for arbitrary
modeled inputs. These checks do not prove the extractor or the compiler.

## Integer conversions

The [conversion tests](../test262-conversions.test.mjs) use 55 numeric
inputs from the pinned Test262 [byte conversion table](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/harness/byteConversionValues.js).
Each [row](conversions.json) records the zero-based index, original input
spelling and both expected integers. The 110 comparisons come from two
columns of this harness resource. For example, row 5 maps 2147483648 to
−2147483648 in the signed column and 2147483648 in the unsigned column.

The [JavaScript compiler checks](../javascript.test.mjs) also replay
the two conversions on `undefined` and the 32 division expressions below.
Run `npm run test:javascript` to include this path.

- Node runs `x | 0` and `x >>> 0` and also checks `Int32Array` and
  `Uint32Array` against those columns.
- The abstract machine evaluates both [operators](../../Leaner/Source/Operators.lean)
  and must finish with exactly one numeric return per expression.
- Leaner translates two functions with a `number` parameter. The test runs
  both generated definitions on every numeric input. Lean also proves
  that their results agree with the corresponding machine traces for
  every modeled Number.

The test checks the direct Lean conversion primitives separately. Every
Lean path runs in the evaluator and checks all results in the kernel.
Inputs and outputs are compared by binary64 encoding, preserving the
distinction between the inputs `-0` and `+0`. The Lean paths share numeric
primitives. The expected integers come directly from Test262.

Row 20 contains `undefined`. Node and the machine separately check that
both conversions yield positive zero. The generated functions accept only
Numbers, so this row stays outside the 110 comparisons.

## Division

The division tests use the reviewed [expressions](division.json) from the four Test262
scripts selected in the [corpus inventory](../corpus/inventory.mjs).

| Original script | Numbered checks | Values compared | Behavior |
| --- | ---: | ---: | --- |
| [T4](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/expressions/division/S11.5.2_A4_T4.js) | 4 | 4 | Infinity divided by infinity |
| [T8](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/expressions/division/S11.5.2_A4_T8.js) | 6 | 12 | Signed zeros and reciprocals |
| [T9](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/expressions/division/S11.5.2_A4_T9.js) | 5 | 6 | Overflow and division grouping |
| [T10](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/test/language/expressions/division/S11.5.2_A4_T10.js) | 8 | 10 | Subnormal rounding and underflow |

Each row ID identifies the file and original check number. Eight
`_reciprocal` rows retain the additional sign checks. The `_rhs` row
preserves the second expression of T9 check 5. Test262 requires the two
groupings to differ. The comparison also checks each result against its own
expected word. It compares all 64 bits, including zero signs, and treats
all NaN encodings as a single class.

### What runs

The [comparison](division.mjs) reconstructs each file's ordered conditions.
A failed condition returns false in place of throwing a Test262Error.
Reciprocal checks run only after their primary check succeeds.

- Node.js executes the extracted expressions and conditions in a JS module.
- The Lean [local machine](../../Leaner/Source/Local.lean) runs syntax trees
  with literal operands, division, comparisons, branches and returns. A
  narrow test adapter uses the TypeScript parser for grouping. It encodes
  signed constants before execution. A rejected or unfinished run fails.
- Leaner translates TypeScript functions containing the same expressions
  and conditions. The test runs their generated Lean definitions.

The operands are numbers throughout. The JS and TS wrappers use
`Number.isNaN` for the original global `isNaN`. The machine tests
self-inequality. The Lean evaluator reports each numeric result, and
the kernel separately checks each value and each file's successful outcome.
Another test calls the shared Lean division primitive directly. These Lean
paths share arithmetic code. The expected words are specified independently.

The [tests](../test262.test.mjs) detect a flipped zero sign, missing or
duplicated output and changed grouping. Agreement covers these inputs.
The comparison does not prove the adapter, compiler or full ECMAScript model.

## Original scripts on Node.js

Run `npm run test:test262:bigint:reference` for BigInt or
`npm run test:test262:reference` for Number division. Both require Docker with the
Node image pinned in the [baseline Dockerfile](../baseline/linux/Dockerfile)
already available locally. Under the [offline cache](../corpus/README.md#check-a-separately-supplied-cache)
at `target/corpus-cache/tc39/test262/61dc4de40b466df629a796773055b825e7a9e8fe/`,
preserve `harness/assert.js`, `harness/sta.js` and `LICENSE` exactly as
recorded in [sources.json](../corpus/sources.json). For BigInt add the
22 paths in [bigint-sources.json](bigint-sources.json). For division add
the four scripts linked above and `harness/byteConversionValues.js`.

The [extractor](extract.mjs) checks the cached source hashes and reconstructs
the division expressions, conversion rows and [notices](NOTICE.txt) for comparison
with the checked-in files. To verify these alone, run
`node test/test262/extract.mjs target/corpus-cache`.
For the [BigInt snapshot](extract-bigint.mjs) alone use
`node test/test262/extract-bigint.mjs target/corpus-cache`.
The [reference runner](reference.mjs) runs each selected script twice,
once as supplied and once with a strict-mode directive. Each run gets a
fresh, network-disabled, read-only container with the two original harnesses.
The runner accepts only these synchronous selections. For its JSON report
alone run `node test/test262/reference.mjs --bigint target/corpus-cache`
or omit `--bigint` for division.

A missing Docker client or image, or a denied Docker daemon socket,
blocks the run. Unstarted variants stay skipped. An earlier failed
observation still makes the selection fail. The report attaches an
execution digest only when the worker confirms the exact submitted
script and reaches the test. A timeout, invalid reply or unrecognized
worker error cannot count as a pass.

Only this Node reference runs whole upstream scripts. Both Lean paths
use derived tests. The reference report is development evidence and leaves
the frozen M0 inventory unchanged.
