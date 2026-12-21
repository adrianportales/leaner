# Test262 numeric conversions and division

Run `npm run test:test262` with the project dependencies installed and
Lean and Lake on PATH. This offline comparison also runs during `npm test`.

## Integer conversions

The [conversion tests](../test262-conversions.test.mjs) use 55 numeric
inputs from the pinned Test262 [byte conversion table](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/harness/byteConversionValues.js).
Each [row](conversions.json) records the zero-based index, original input
spelling and both expected integers. The 110 comparisons come from two
columns of this harness resource. For example, row 5 maps 2147483648 to
−2147483648 in the signed column and 2147483648 in the unsigned column.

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

Run `npm run test:test262:reference` separately. It requires Docker with the
Node image pinned in the [baseline Dockerfile](../baseline/linux/Dockerfile)
already available locally. Under the [offline cache](../corpus/README.md#check-a-separately-supplied-cache)
at `target/corpus-cache/tc39/test262/61dc4de40b466df629a796773055b825e7a9e8fe/`,
preserve the four division scripts linked above, `harness/assert.js`,
`harness/sta.js`, `harness/byteConversionValues.js` and `LICENSE` exactly
as recorded in [sources.json](../corpus/sources.json).

The [extractor](extract.mjs) checks the cached source hashes and reconstructs
the division expressions, conversion rows and [notices](NOTICE.txt) for comparison
with the checked-in files. To verify these alone, run
`node test/test262/extract.mjs target/corpus-cache`.
The [reference runner](reference.mjs) runs each original division script twice,
once as supplied and once with a strict-mode directive. Each run gets a
fresh, network-disabled, read-only container with the two original harnesses.
This runner accepts only this synchronous selection. For its JSON report
alone run `node test/test262/reference.mjs target/corpus-cache`.

Only this Node reference runs whole upstream scripts. Both Lean paths
use derived tests. The reference report is development evidence and leaves
the frozen M0 inventory unchanged.
