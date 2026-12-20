# Test262 division

Run `npm run test:test262` with the project dependencies installed and
Lean and Lake on PATH. This offline comparison also runs during `npm test`.
It uses the reviewed [expressions](division.json) from the four Test262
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

## What runs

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
preserve the four paths linked above, `harness/assert.js`, `harness/sta.js`
and `LICENSE` exactly as recorded in [sources.json](../corpus/sources.json).

The [extractor](extract.mjs) checks the cached source hashes and reconstructs
the expressions and [notices](NOTICE.txt) for comparison with the checked-in
files. The [reference runner](reference.mjs) runs each original script twice,
once as supplied and once with a strict-mode directive. Each run gets a
fresh, network-disabled, read-only container with the two original harnesses.
This runner accepts only this synchronous selection. For its JSON report
alone run `node test/test262/reference.mjs target/corpus-cache`.

Only this Node reference runs whole upstream scripts. Both Lean paths
use derived tests. The reference report is development evidence and leaves
the frozen M0 inventory unchanged.
