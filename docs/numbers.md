# Proving properties of TypeScript numbers

TypeScript distinguishes `number` from `bigint` when checking a program. The runtime behavior of arithmetic is defined by JavaScript. Leaner parses the TypeScript source and uses the checked operand types to select Lean operations. The [Number specification](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-number-type) is the reference for the default `--numbers js` mode.

## Try a proof

The source [Numbers.ts](../examples/Numbers.ts) includes this function.

```ts
export function difference(x: number): number {
  return (x + 2) - x;
}
```

Run these commands in the repository with Lean 4.19.0 and Lake on PATH.

```sh
npm ci
cargo run --locked -- --namespace Numbers --verify --check examples/Numbers.ts -o examples/Numbers.lean
lake build NumberProofs
```

[Numbers.lean](../examples/Numbers.lean) uses `JS.Number.ofBits 0x4000000000000000` for the literal 2. The operand of subtraction is a rounded binary64 sum. Combining those operations algebraically would change the answer for some inputs.

A proof module can use the following statements after building the example.

```lean
import Numbers
import Leaner.Theorems

open JS.Number

example : Numbers.difference (ofInt 9007199254740991) = ofInt 1 := by decide
example : Numbers.reciprocal negZero = negInf := by decide
example (x : JS.Number) : Numbers.selfEqual x = !x.isNaN := by
  simp [Numbers.selfEqual]
```

See [NumberProofs.lean](../examples/NumberProofs.lean) for the general proof under range hypotheses. Both the function and the theorem use the binary64 model. No change to `--numbers int` is necessary.

## Supported expressions

| Operation | Behavior |
| --- | --- |
| Numeric literals, unary `+` and `-` | Rust converts a checked literal token to its 64-bit representation. Unary negation flips the sign of either zero. |
| `+`, `-`, `*`, `/` | Binary64 arithmetic including subnormals, overflow, signed division by zero and NaN propagation |
| `%` | [ECMAScript remainder](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-remainder) uses a truncated quotient and preserves the dividend's sign, including negative zero. |
| `<`, `<=`, `>`, `>=` | Any comparison with NaN yields false. Signed zeros compare equal. Either operand may be a BigInt. Finite mixed comparisons scale both values to integer multiples of 2⁻¹⁰⁷⁴. |
| `===`, `!==` | NaN is unequal to itself. The sign of zero is ignored. |
| `Object.is(a, b)` | Structural equality for two modeled numbers. Distinguishes signed zeros and equates NaNs. |
| `~`, `&`, `\|`, `^`, `<<`, `>>`, `>>>` | [32-bit coercion](https://tc39.es/ecma262/multipage/abstract-operations.html#sec-toint32) and shift counts reduced modulo 32. Unsigned right shift returns an unsigned result. |
| `Number.isNaN`, `Number.isFinite`, `Number.isInteger`, `Number.isSafeInteger` | Supported for numeric arguments. Shadowed built-ins use their local bindings. |
| `Infinity`, `NaN`, `Number` constants | Includes `EPSILON`, `MIN_VALUE`, `MAX_VALUE`, safe integer bounds, `NaN` and both infinities. |
| `array.length` | Converts the length of the corresponding Lean list to a Number. Use lists of realizable JavaScript array lengths. |

The same arithmetic and binary bitwise operators work in compound assignments to local `let` bindings. The underlying compiler still requires boolean conditions, type-compatible operands and ordinary unmodified built-ins. TypeScript can diagnose comparisons with a literal global `NaN` as always false. Use `Number.isNaN(x)` to test for NaN.

Unsupported forms receive diagnostics. These include implicit coercions, string parsing, the `Number(...)` constructor, mixed arithmetic and equality, `Math` functions, Number exponentiation, direct memory access and observability of NaN payloads. The alternative `int` and `reject` modes are described in the [semantic contract](semantics.md).

## How the runtime works

- [Binary64.lean](../Leaner/Runtime/Binary64.lean) represents the language value set with a single NaN, two infinities and finite values with a sign and a bounded magnitude field. The latter stores the biased exponent and fraction. All 64-bit NaN encodings map to one value. `toBits` writes a canonical quiet NaN.
- Each finite absolute value is an integer number of units of size 2⁻¹⁰⁷⁴. For an exponent field of zero the fraction is the unit count. Otherwise the count is `(2^52 + fraction) * 2^(exponent - 1)`.
- [Arithmetic.lean](../Leaner/Runtime/Arithmetic.lean) handles exceptional operands explicitly. For finite inputs it forms the exact result as a ratio of integer unit counts. The numerator and denominator are never rounded separately. The spacing is determined by the top bit of the integer quotient, with a minimum spacing of one unit. The algorithm rounds once to the nearest representable significand, choosing the even one on ties. A carry into the next exponent can cause overflow.
- [Bitwise.lean](../Leaner/Runtime/Bitwise.lean) truncates finite inputs toward zero, maps nonfinite inputs to zero and operates on the low 32 bits.
- The runtime uses ordinary Lean definitions that reduce in the kernel. It needs no host floating-point operations, native proof oracle or third-party Lean dependencies.

## Using the library in a separate Lake project

Keep the source of this package pinned alongside your proofs. Use the same runtime revision as the compiler. Add a local dependency to the consuming project's `lakefile.toml`, adjusting the relative path to the Leaner checkout.

```toml
[[require]]
name = "leaner"
path = "../leaner"
```

Run `lake update` and build the consuming proof target. Generated numeric files import `Leaner.Runtime.Number`. Proofs may additionally import `Leaner.Theorems`. The CLI's `--verify` builds its own packaged runtime in a temporary directory and checks the emitted module in isolation. It does not configure the consuming project. A source fingerprint checks the original input, so pin and review the runtime dependency separately.

## What is proved

| Module | Selected results |
| --- | --- |
| [Number](../Leaner/Theorems/Number.lean) | Encoding round trip, negation involution, self-comparison laws, addition commutativity and finite self-subtraction |
| [Rounding](../Leaner/Theorems/Rounding.lean) | Bounded exponent search computes floor log₂, the integer quotient rounder stays within half a unit and breaks ties toward even |
| [Encoding](../Leaner/Theorems/Encoding.lean) | Every integer with magnitude below 2⁵³ encodes exactly and truncates back to itself |
| [Integers](../Leaner/Theorems/Integers.lean) | Safe input and result bounds justify integer addition, subtraction and multiplication. Multiplication by zero can produce negative zero, so the structural multiplication lemma requires a nonzero product. |
| [Bitwise](../Leaner/Runtime/Bitwise.lean) | Signed and unsigned conversion bounds, signed in-range conversion and self-operation rules |

The theorem library proves properties of these definitions. It does not establish full conformance of the runtime to an independently formalized ECMAScript standard or correctness of the compiler. The [differential suite](../test/number-differential.test.mjs) executes trusted TypeScript fixtures in Node and compares the resulting bits with the generated Lean program. It covers exceptional values and fixed-seed samples. Testing and theorems have different roles in the assurance argument.
