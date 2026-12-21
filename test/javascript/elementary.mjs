// Deterministic differential check against Node 22.16.0. Run in Bash at the repository root.
// mkdir -p target
// lake build Leaner.Source.Elementary
// lake env lean -c target/elementary.c test/javascript/elementary.lean
// ir=.lake/build/ir/Leaner
// leanc -O1 -o target/elementary "$ir"/Runtime/{Binary64,Arithmetic,Bitwise,Number}.c "$ir"/Source/{Power,Elementary}.c target/elementary.c
// node test/javascript/elementary.mjs --inputs >target/elementary.in
// target/elementary <target/elementary.in >target/elementary.out
// node test/javascript/elementary.mjs target/elementary.out
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const unary = ['exp', 'log', 'expm1', 'log1p', 'log2', 'log10', 'cbrt',
  'sinh', 'cosh', 'tanh', 'asinh', 'acosh', 'atanh'];
const view = new DataView(new ArrayBuffer(8));
function word(x) {
  if (Number.isNaN(x)) return 0x7ff8000000000000n;
  view.setFloat64(0, x);
  return view.getBigUint64(0);
}
function value(n) {
  view.setBigUint64(0, n);
  return view.getFloat64(0);
}

const samples = [NaN, Infinity, -Infinity, 0, -0];
const vectors = [[], [NaN], [Infinity, NaN], [NaN, -Infinity], [-0], [0, -0],
  [3, 4], [3, 4, 12], [value(3n), value(4n)], [Number.MAX_VALUE, Number.MAX_VALUE],
  Array(256).fill(Number.MIN_VALUE), [1, ...Array(256).fill(2 ** -28)]];
for (let exponent = -1074; exponent <= 1023; exponent++) {
  const x = 2 ** exponent;
  samples.push(x, -x);
  vectors.push([x, -x], [x, 2 ** (exponent - 26), 2 ** (exponent - 53)]);
}
for (const x of [2 ** -1022, 2 ** -56, 2 ** -27, 0.5, Math.LN2, 1, 2, 3, 8, 10,
  19, 710, ...[1023, 1024, 1025, 1074, 1075, 1076].map(e => e * Math.LN2), Number.MAX_VALUE]) {
  for (const n of [word(x) - 1n, word(x), word(x) + 1n]) samples.push(value(n), -value(n));
}

let seed = 0x3c6ef372fe94f82bn;
function next() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n);
  return seed;
}
function sample() {
  return Number(next() >> 11n) / 2 ** 52 - 1;
}
for (let i = 0; i < 512; i++) {
  samples.push(value(next()), sample(), 750 * sample(), 20 * sample(),
    1 + sample() * 2 ** -42, sample() * 2 ** -54, value(next() % (1n << 52n)));
  vectors.push([value(next()), value(next())], Array.from({ length: i % 13 + 1 }, sample));
}

const cases = [...samples.map(x => ['u', [x]]), ...vectors.map(xs => ['h', xs])];
if (process.argv[2] === '--inputs') {
  for (const [op, xs] of cases) process.stdout.write([op, ...xs.map(word)].join(' ') + '\n');
} else {
  const lines = readFileSync(process.argv[2], 'utf8').trimEnd().split('\n');
  assert.equal(lines.length, cases.length);
  const counts = [0, 0, 0];
  for (const [i, [op, xs]] of cases.entries()) {
    const names = op === 'u' ? unary : ['hypot'];
    const words = lines[i].split(' ').map(BigInt);
    assert.equal(words.length, names.length);
    for (const [j, name] of names.entries()) {
      const expected = word(Math[name](...xs)), actual = words[j];
      const d = expected < actual ? actual - expected : expected - actual;
      // Require identical special cases. The distance limit for implementation-
      // approximated results is a regression threshold chosen for this test.
      const special = !xs.every(Number.isFinite) || xs.every(x => x === 0) ||
        !Number.isFinite(value(expected)) || value(expected) === 0;
      if (d > 2n || (special && d !== 0n) || actual >> 63n !== expected >> 63n ||
          (d !== 0n && !Number.isFinite(value(actual)))) {
        assert.fail(`row ${i} ${name}(${xs}): got ${actual}, Node returned ${expected}`);
      }
      counts[Number(d)]++;
    }
  }
  console.log(`Node ${process.version} comparisons, exact/one/two words apart: ${counts.join('/')}`);
}
