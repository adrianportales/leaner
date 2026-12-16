# VS Code integer conversions

**The byte conversion is bounded and idempotent. The 32-bit conversion can return a negative number.** Lean proved both statements for the definitions generated from VS Code's complete [`uint.ts` module](uint.ts). The result concerns this module at the pinned revision. Whether any editor feature passes affected inputs or depends on unsigned output is a separate question.

## Source and translation

| Artifact | Details |
| --- | --- |
| Upstream | [microsoft/vscode, src/vs/base/common/uint.ts](https://github.com/microsoft/vscode/blob/5c6958af0a7f476e35087488e2eb2f1e61f4c89f/src/vs/base/common/uint.ts) |
| Commit | [`5c6958af0a7f476e35087488e2eb2f1e61f4c89f`](https://github.com/microsoft/vscode/commit/5c6958af0a7f476e35087488e2eb2f1e61f4c89f) |
| Git blob | `347af57eec20d0dbaf6380784408a32dca65a327` |
| Source SHA-256 | `0b1102ade974b21bd46bd789027c2dd7959366202e9b87287b13be0a8cf3b05a` |
| License | [Microsoft MIT license](LICENSE.txt) from the [same revision](https://github.com/microsoft/vscode/blob/5c6958af0a7f476e35087488e2eb2f1e61f4c89f/LICENSE.txt) |
| Leaner output | [VSCodeUInt.lean](VSCodeUInt.lean) |
| Checked theorems | [VSCodeProofs.lean](VSCodeProofs.lean) |

The source is a byte-for-byte snapshot. No functions were extracted or edited. Leaner reads the top-level numeric `const enum`, resolves constant member values with TypeScript 5.9.3 and emits binary64 literals. It translates both functions in `--numbers js` mode. The proof module imports that generated module directly.

## What Lean proved

For **every** modeled JavaScript number, including fractional inputs, both zeros, infinities and NaN, `toUint8` returns the encoding of an integer in `[0, 255]`. The function preserves each byte value. Converting its output a second time gives the identical value. The general specification also describes truncation toward zero, clamping, and the exceptional values.

For **every** modeled JavaScript number `x`, the result of `toUint32(x)` is negative **if and only if** `2³¹ ≤ x ≤ 2³² − 1`. For every integer in that interval, the exact result is `x − 2³²`. Applying the function twice can change the result.

| TypeScript input | `toUint8` | `toUint32` |
| ---: | ---: | ---: |
| `NaN` | 0 | 0 |
| 254.99 | 254 | 254 |
| 2,147,483,647 | 255 | 2,147,483,647 |
| 2,147,483,648 | 255 | −2,147,483,648 |
| 4,294,967,295 | 255 | −1 |
| 4,294,967,296 | 255 | 4,294,967,295 |
| `Infinity` | 255 | 4,294,967,295 |

The source checks the upper bound with a strict comparison. At exactly 4,294,967,295 it reaches `v | 0`. JavaScript [bitwise OR](https://tc39.es/ecma262/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-bitwiseOR) interprets the low 32 bits as signed. All 32 bits are set here, so the result is −1. Just above the bound, the earlier return supplies 4,294,967,295 directly. Running the conversion again on −1 yields 0.

The proof splits on the actual generated branches. [Order.lean](../../Leaner/Theorems/Order.lean) establishes that truncation respects order on finite values. The proof uses the largest representable value below 2³¹ to settle the cutoff for fractions. [Int32.lean](../../Leaner/Theorems/Int32.lean) connects bitwise OR with zero to the signed 32-bit conversion and proves how its upper half wraps.

## Reproduce

From the repository root with Rust, Cargo, Node, npm, Lean 4.19.0 and Lake on PATH, run the focused checks.

```sh
npm ci
cargo build --locked
npm run example:vscode -- --check
node test/build-runtime.mjs
node --test test/vscode.test.mjs
lake build VSCodeProofs
```

Run `npm run example:vscode` without `--check` to regenerate the Lean module. Run `npm run verify` for all tests, freshness checks, proof builds and the axiom audit.

The [differential test](../../test/vscode.test.mjs) checks the pinned hash before executing the fixture. A full TypeScript compiler emit inlines the enum constants. Node evaluates the result on 432 inputs, including every byte and adjacent binary64 values around the cutoffs. Both functions' outputs are compared bit for bit with Lean, giving 864 comparisons.

The proof and the execution tests answer different questions. Lean verifies the statements for the generated definitions. Comparing with Node checks the translation on a finite sample. Transferring the theorems to the source still assumes the compiler and the [numeric runtime](../../docs/numbers.md) implement the source semantics correctly.
