import assert from 'node:assert/strict';
import test from 'node:test';
import { executeFixture, translate, verify } from './support.mjs';

// Check direct expressions and their assignment forms independently.
const fixture = `
export function words(x: number, y: number): number[] {
  let a = x, b = x, c = x, d = x, e = x, f = x;
  a &= y;
  b |= y;
  c ^= y;
  d <<= y;
  e >>= y;
  f >>>= y;
  return [~x, x & y, x | y, x ^ y, x << y, x >> y, x >>> y, a, b, c, d, e, f];
}
`;

const pairs = [
  [0, -0], [-0, -1], [-1, 0], [-1, 1], [-5.75, 1.9],
  [1, -1], [1, 31], [1, 32], [1, 33], [1, -33.75],
  [0x8000_0000, 31], [0x7fff_ffff, 1], [0xffff_ffff, 0xffff_ffff],
  [0x1_0000_0001, 32], [-0x1_0000_0001, 33], [0x5555_5555, 0xaaaa_aaaa],
  [Number.MAX_SAFE_INTEGER, Number.MIN_SAFE_INTEGER],
  [-(2 ** 53) - 2, 2 ** 32 + 2], [Number.MAX_VALUE, -0.25],
  [Number.MIN_VALUE, 3.5], [NaN, 1], [Infinity, -3], [-Infinity, Infinity],
  [-123, NaN], [-123, -Infinity],
];

function bits(value) {
  const buffer = new DataView(new ArrayBuffer(8));
  buffer.setFloat64(0, value);
  return buffer.getBigUint64(0).toString();
}

test('ToInt32 and ToUint32 obey their bounds and truncate before wrapping', t => {
  verify(t, `import Leaner.Runtime.Number
open JS.Number
example (x : JS.Number) : -(2^31) ≤ toInt32 x ∧ toInt32 x < 2^31 := toInt32_bounds x
example (x : JS.Number) : toUint32 x < 2^32 := toUint32_lt x
example (x : JS.Number) : bitAnd x x = ofInt (toInt32 x) := by simp
example (x : JS.Number) : bitOr x x = ofInt (toInt32 x) := by simp
example (x : JS.Number) : bitXor x x = ofInt 0 := by simp
example (x : JS.Number) (lo : -(2^31) ≤ truncInt x) (hi : truncInt x < 2^31) :
    toInt32 x = truncInt x := toInt32_of_bounds x lo hi
example : toInt32 (ofBits 0xc017000000000000) = -5 := by decide
example : toUint32 (ofBits 0xc017000000000000) = 4294967291 := by decide
example : toInt32 (ofBits 0x41e0000000000000) = -2147483648 := by decide
example : toUint32 (ofBits 0x7ff0000000000000) = 0 := by decide
example : toUint32 (ofBits 0x7ff8000000000000) = 0 := by decide
`);
});

test('bitwise operators agree with TypeScript execution, including shift counts modulo 32', async t => {
  const code = translate(fixture, { namespace: 'Bitwise' });
  const { words } = await executeFixture(fixture);
  const checks = pairs.map(([x, y]) =>
    `#eval showWords (JS.Number.ofBits ${bits(x)}) (JS.Number.ofBits ${bits(y)})`);
  const log = verify(t, code + `
def showWords (x y : JS.Number) : IO Unit :=
  IO.println ("WORDS " ++ String.intercalate " "
    ((Bitwise.words x y).map (fun n => toString (JS.Number.toBits n))))
${checks.join('\n')}
`);
  if (log === null) return;
  // Decimal strings avoid any precision loss from parsing a 64-bit word as a number.
  const actual = [...log.matchAll(/^WORDS ([0-9 ]+)\r?$/gm)].map(m => m[1].split(' '));
  assert.equal(actual.length, pairs.length);
  for (const [i, [x, y]] of pairs.entries()) {
    assert.deepEqual(actual[i], words(x, y).map(bits), `x = ${x}, y = ${y}`);
  }
});
