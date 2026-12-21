// Deterministic differential check against Node 22.16.0. From the repository root in Bash:
// mkdir -p target
// lake build Leaner.Source.Power
// lake env lean -c target/power.c test/javascript/power.lean
// ir=.lake/build/ir/Leaner
// leanc -O1 -o target/power "$ir"/Runtime/{Binary64,Arithmetic,Bitwise,Number}.c "$ir"/Source/Power.c target/power.c
// node test/javascript/power.mjs --inputs >target/power.in
// target/power <target/power.in >target/power.out
// node test/javascript/power.mjs target/power.out
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const view = new DataView(new ArrayBuffer(8));
const sign = 1n << 63n;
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
  return [value(word(x) - 1n), x, value(word(x) + 1n)];
}
function signed(values) {
  return values.flatMap(x => [x, -x]);
}

const pairs = [];
const near = [Number.MIN_VALUE, ...neighbors(2 ** -1022), ...neighbors(0.5),
  ...neighbors(1), ...neighbors(2), 3, 9, 81, Math.PI, Number.MAX_VALUE];
const boundaries = [0, Infinity, ...near, ...[64, 1024, 1075, 2 ** 53, 2 ** 64].flatMap(neighbors)];
for (const x of [NaN, ...signed(boundaries)]) {
  for (const y of [NaN, ...signed([...boundaries, 1.5, 8.5, 1074, 2 ** 32 - 1])]) pairs.push([x, y]);
}
// Cross the overflow, minimum-normal and half-minimum-subnormal thresholds.
for (const x of near) {
  if (x === 1) continue;
  for (const z of [1024, -1022, -1075]) {
    for (const y of neighbors(z / Math.log2(x))) pairs.push([x, y]);
  }
}
for (const x of signed([0.5, 2, 3, 1 + Number.EPSILON, 1 - Number.EPSILON / 2])) {
  for (let n = -1100; n <= 1100; n++) pairs.push([x, n]);
}
// Fixed seed. Mix arbitrary words with finite, mostly unsaturated powers.
let seed = 0x6a09e667f3bcc909n;
function next() {
  seed = BigInt.asUintN(64, seed * 6364136223846793005n + 1442695040888963407n);
  return seed;
}
function sample() {
  return Number(next() >> 11n) / 2 ** 53;
}
for (let i = 0; i < 4096; i++) {
  pairs.push([value(next()), value(next())]);
  pairs.push([Math.abs(value(next())), 4 * sample() - 2]);
  pairs.push([0.5 + 1.5 * sample(), 2000 * sample() - 1000]);
  pairs.push([1 + (sample() - 0.5) * 2 ** -42, (sample() - 0.5) * 2 ** 55]);
  pairs.push([4 * sample() - 2, Math.floor(130 * sample()) - 65]);
}

if (process.argv[2] === '--inputs') {
  for (const [x, y] of pairs) process.stdout.write(`${word(x)} ${word(y)}\n`);
} else {
  const results = readFileSync(process.argv[2], 'utf8').trimEnd().split('\n').map(BigInt);
  assert.equal(results.length, pairs.length);
  let adjacent = 0;
  for (const [i, [x, y]] of pairs.entries()) {
    const actual = results[i], expected = word(x ** y);
    if (actual === expected) continue;
    // ECMA-262 §6.1.6.1.3 step 13 permits implementation approximation.
    // One adjacent word is a local regression threshold, not a spec bound.
    const approximated = Number.isFinite(x) && Number.isFinite(y) && x !== 0 && y !== 0 &&
      Math.abs(x) !== 1 && (x > 0 || Number.isInteger(y));
    const distance = actual > expected ? actual - expected : expected - actual;
    if (!approximated || distance !== 1n || (actual & sign) !== (expected & sign) ||
        Number.isNaN(value(actual))) {
      assert.fail(`case ${i}: ${word(x)} ** ${word(y)} yielded ${actual}, Node yielded ${expected}`);
    }
    adjacent++;
  }
  console.log(`${pairs.length} powers vs ${process.version}: ${pairs.length - adjacent} exact matches, ${adjacent} adjacent`);
}
