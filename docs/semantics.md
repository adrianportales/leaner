# TypeScript semantic contract

This page describes the typed TypeScript compiler. The [JavaScript guide](javascript.md) covers the separate execution model and byte certificates.

The intended correspondence is between the result of calling a supported TypeScript function in a successfully initialized ES2022 module and the value of its generated Lean definition on related inputs. The observation is a returned value. Time, memory, allocation, stack depth, object identity, debug metadata and runtime resource limits are outside this model.

## Boundary assumptions

A TypeScript annotation is erased at runtime. The caller must establish the value relation, especially for data from JavaScript, a network or a cast elsewhere in the application.

| Source value | Required relation to Lean |
| --- | --- |
| `number` in default mode | The corresponding binary64 value in `JS.Number`. Preserve the sign of zero. All NaN payloads represent the same language value. |
| `bigint` | The same mathematical integer. Arithmetic must finish without exhausting engine resources. |
| `boolean` | The same truth value. |
| `string` | A sequence of well-formed UTF-16 code units decoded into the same Unicode scalar sequence in Lean. No normalization is applied. |
| Record | Each declared field is an own data property with a related value. Readonly and ordinary data fields are read as immutable values. |
| Array | A finite, dense ordinary array with the standard iterator and a related value for every index, in order. |
| `number` in integer mode | A finite safe integer with an equal `Int` value, subject to the additional obligations below. |

Use plain data. Exclude getters, proxies, sparse arrays, effects during iteration, custom prototypes that alter behavior, and concurrent mutation. Aliasing is harmless only for observations that ignore identity and mutation. For results containing records or arrays, compare the represented data. The model does not capture whether an object was freshly allocated.

The comparison assumes an unmodified JavaScript environment, valid data throughout evaluation and enough resources for both executions. The compiler never inserts dynamic input validation.

## Numbers

The default, `--numbers js`, preserves binary64 operations using the [Lean runtime](numbers.md). Use `--numbers reject` to prohibit a `number` annotation, numeric literals without the `n` suffix and array length. The compiler keeps `bigint` distinct from `number` during checking in all three modes.

In the default mode, a top-level numeric `const enum` is erased. For a named read such as `Constants.MAX_UINT_8`, Leaner uses the pinned TypeScript checker's resolved member symbol and constant value, including the positive zero that `tsc` emits for an inlined negative-zero member. This assumes TypeScript's ordinary constant inlining. Runtime, ambient, merged, string and mixed enums, enum type annotations, computed field reads and nonfinite member values are outside this subset. The [VS Code example](../examples/vscode/README.md) checks the whole module against a full TypeScript emit.

Under `--numbers int`, the accepted literals are nonnegative decimal, binary, octal and hexadecimal safe integers with optional separators. Negation is a separate operation. Decimal points, exponent notation, unsafe literals and nonfinite constants are rejected. These syntax checks alone cannot establish the numeric assumptions for a whole execution.

For a proof in this mode to transfer, establish that inputs and **every intermediate arithmetic result on the executed path** lie within `[-(2^53 - 1), 2^53 - 1]` and are integers. This is a sufficient range condition for the supported arithmetic. Treat both zeros as the same observation or prove that signed zero cannot affect your property. Exclude NaN, infinity and fractions. A proof for every Lean integer can be restricted to a safe input domain, but that restriction still needs an argument about intermediate results. The compiler currently emits no such proof obligations.

## Operators and control flow

- Both numeric types have unary minus and binary `+`, `-`, `*`, `<`, `<=`, `>` and `>=`. The binary64 mode additionally supports unary plus, division, remainder, bitwise operations and selected numeric predicates. The same-type string `+` is concatenation.
- BigInt `/` and `%` require a nonzero BigInt literal divisor, optionally negated. The quotient truncates toward zero and a nonzero remainder has the dividend's sign. BigInt `**` requires an unsigned BigInt literal exponent, including zero. These restrictions exclude zero divisors and negative exponents, which throw `RangeError`. As with multiplication, the result must fit the engine's resource limits.
- In `--numbers js`, ordering may mix a Number and a BigInt. Finite values are compared exactly, infinities bound every integer and all four comparisons with NaN are false. Mixed arithmetic and mixed equality remain unsupported.
- Scalar `===` and `!==` use JS strict equality. For numbers, NaN is unequal to itself and the two zeros compare equal. Numeric `Object.is` treats the zeros as distinct and considers two NaNs equal. Reference equality is rejected. Well-formed UTF-16 has a unique scalar decoding, which preserves equality and concatenation. String indexing, ordering and length need a different UTF-16 model.
- Conditions require booleans. The right-hand side of short-circuit logic has no observable effects in this fragment. All supported operations are total on modeled values under the resource assumptions.
- Module-level mutable state, callbacks, dynamic dispatch and function values are excluded. A zero-argument function becomes a Lean value. Its body is pure, so repeated evaluation is observationally equivalent under the value relation.
- A record type is identified by its declaration. Aliases preserve that identity. TypeScript may accept a wider object where fewer fields are requested. The compiler rejects that conversion unless the types agree in the model.
- A loop must have a constant loop variable and update exactly one outer `let` binding. It may also use temporary locals and nested folds. The iteration source is evaluated once. There is no early exit, `break` or `continue`.
- Constants in a module retain JavaScript initialization order restrictions. A conservative dependency check can reject an unreachable forward read. Recursive functions and cyclic declarations are rejected even if the specific call would terminate.

## Interpreting a result

For the quota example, the theorem applies to all nonnegative input budgets and every finite list of modeled requests. To apply it to real calls, check that the source being deployed matches the generated module, all amounts and the budget are actual bigints, each flag is boolean, and the request collection satisfies the data assumptions. The theorem gives a bound on the final total. A separate specification is needed for order, fairness or exact allocation policy.

A Lean error, a stale output file or a translation diagnostic should fail the proof check. Keep the old output for review if useful, but never treat an earlier build as evidence about a changed program.
