// Deterministic differential check against Node 22.16.0. Run in Bash from the repository root.
// mkdir -p target
// lake build Leaner.Source.Trig
// lake env lean -c target/trig.c test/javascript/trig.lean
// ir=.lake/build/ir/Leaner
// leanc -O1 -o target/trig "$ir"/Runtime/{Binary64,Arithmetic,Bitwise,Number}.c "$ir"/Source/{Power,Elementary,Trig}.c target/trig.c
// node test/javascript/trig.mjs --inputs >target/trig.in
// target/trig <target/trig.in >target/trig.out
// node test/javascript/trig.mjs target/trig.out
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const unary = ['sin', 'cos', 'tan', 'atan', 'asin', 'acos'];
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
function neighbors(x) {
  return [-1n, 0n, 1n].map(delta => value(word(x) + delta));
}
const limits = [NaN, ...[0, Number.MIN_VALUE, 2 ** -1022, 1, Number.MAX_VALUE, Infinity]
  .flatMap(x => [x, -x])];
const cases = limits.map(x => [x]);
for (const y of limits) for (const x of limits) cases.push([y, x]);
for (const x of [2 ** -100, 0.4, Math.PI / 4, 1, Math.PI / 2, Math.PI, 3 * Math.PI / 2]) {
  for (const n of neighbors(x)) cases.push([n], [-n], [n, 1], [1, n], [-n, -1], [-1, -n]);
}
for (let exponent = -1074; exponent <= 1023; exponent++) {
  const x = 2 ** exponent;
  cases.push([x], [-x], [x, 1], [-1, x], [x, -x]);
  if (exponent >= 0) for (const n of neighbors(Math.PI / 2 * x)) cases.push([n], [-n]);
}
// Positive and negative ratios exactly halfway between subnormals.
for (let i = 1n; i < 1024n; i += 2n) cases.push([value(i), 2], [-value(i), 2]);

let seed = 0x510e527fade682d1n;
function next() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n);
  return seed;
}
function sample() {
  return Number(next() >> 11n) / 2 ** 52 - 1;
}
for (let i = 0; i < 2048; i++) {
  cases.push([value(next())], [sample()], [sample() * 1e12], [value(next()), value(next())],
    [sample(), sample()], [1 - Math.abs(sample()) * 2 ** -42]);
}

if (process.argv[2] === '--inputs') {
  for (const xs of cases) process.stdout.write(xs.map(word).join(' ') + '\n');
} else {
  const lines = readFileSync(process.argv[2], 'utf8').trimEnd().split('\n');
  assert.equal(lines.length, cases.length);
  const counts = [0, 0];
  for (const [i, xs] of cases.entries()) {
    const names = xs.length === 1 ? unary : ['atan2'];
    const results = lines[i].split(' ').map(BigInt);
    assert.equal(results.length, names.length);
    for (const [j, name] of names.entries()) {
      const actual = results[j], expected = word(Math[name](...xs));
      const distance = actual > expected ? actual - expected : expected - actual;
      // The local tolerance for implementation approximations does not
      // apply to special values, signed axes, or a change of sign.
      const special = xs.some(x => x === 0 || !Number.isFinite(x)) ||
        Number.isNaN(value(expected));
      if (distance > 1n || (special && distance !== 0n) || (actual >> 63n) !== (expected >> 63n)
          || (distance !== 0n && !Number.isFinite(value(actual)))) {
        assert.fail(`case ${i} ${name}(${xs}): got ${actual}, Node returned ${expected}`);
      }
      counts[Number(distance)]++;
    }
  }
  console.log(`Node ${process.version} comparisons: ${counts[0]} exact, ${counts[1]} adjacent`);
}
