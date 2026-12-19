import assert from 'node:assert/strict';
import test from 'node:test';
import { verify } from './support.mjs';

// Pair hand-written strict JS functions with independent source trees. The
// machine does not parse these functions. Only these trusted fixtures run.
const cases = [
  ['assignment changes tags', () => {
    let x = false; x = 4n; x = x === 4n; return x + true;
  }, `.seq (.declare "x" true (.lit (.bool false)))
     (.seq (.assign "x" (.lit (.bigint 4)))
     (.seq (.assign "x" (.bin .strictEq (.read "x") (.lit (.bigint 4))))
       (.ret (.bin .add (.read "x") (.lit (.bool true))))))`],
  ['shadow and update an outer cell', () => {
    let x = 7n, y = false; { const x = 3n; y = x; } return x + y;
  }, `.seq (.declare "x" true (.lit (.bigint 7)))
     (.seq (.declare "y" true (.lit (.bool false)))
     (.seq (.block (.seq (.declare "x" false (.lit (.bigint 3))) (.assign "y" (.read "x"))))
       (.ret (.bin .add (.read "x") (.read "y")))))`],
  ['temporal dead zone hides outer binding', () => {
    const x = 1n; { return x; let x = 2n; }
  }, `.seq (.declare "x" false (.lit (.bigint 1)))
       (.block (.seq (.ret (.read "x")) (.declare "x" true (.lit (.bigint 2)))))`],
  ['temporal dead zone blocks assignment', () => {
    x = true; let x;
  }, `.seq (.assign "x" (.lit (.bool true))) (.declare "x" true (.lit .undefined))`],
  ['const assignment', () => {
    const x = 1n; x = 2n;
  }, `.seq (.declare "x" false (.lit (.bigint 1))) (.assign "x" (.lit (.bigint 2)))`],
  ['initializer sees own uninitialized cell', () => {
    let x = x;
  }, `.declare "x" true (.read "x")`],
  ['implicit undefined', () => {
    let x; return x;
  }, `.seq (.declare "x" true (.lit .undefined)) (.ret (.read "x"))`],
  ['short circuit preserves signed zero', () => -0 && 1n / 0n,
    `.ret (.andThen (.lit (.number .negZero)) (.bin .div (.lit (.bigint 1)) (.lit (.bigint 0))))`],
  ['NaN selects BigInt fallback', () => NaN || 3n,
    `.ret (.orElse (.lit (.number .nan)) (.lit (.bigint 3)))`],
  ['conditional skips mixed addition', () => 0n ? 1n + 2 : -0,
    `.ret (.choose (.lit (.bigint 0)) (.bin .add (.lit (.bigint 1)) (.lit (.number .zero)))
       (.lit (.number .negZero)))`],
  ['mixed arithmetic throws', () => 0 + 0n,
    `.ret (.bin .add (.lit (.number .zero)) (.lit (.bigint 0)))`],
  ['mixed comparison keeps precision', () => 9007199254740992 < 9007199254740993n,
    `.ret (.bin .lt (.lit (.number (.ofInt 9007199254740992))) (.lit (.bigint 9007199254740993)))`],
  ['signed zeros compare equal', () => -0 === 0,
    `.ret (.bin .strictEq (.lit (.number .negZero)) (.lit (.number .zero)))`],
  ['NaN is unequal to itself', () => NaN === NaN,
    `.ret (.bin .strictEq (.lit (.number .nan)) (.lit (.number .nan)))`],
  ['numeric rounding at the safe integer limit', () => {
    let x = 9007199254740991; x = x + 2; return x;
  }, `.seq (.declare "x" true (.lit (.number (.ofInt 9007199254740991))))
       (.seq (.assign "x" (.bin .add (.read "x") (.lit (.number (.ofInt 2))))) (.ret (.read "x")))`],
  ['while reenters a fresh block', () => {
    let i = 3n; while (i) { const last = i; i = last - 1n; } return i;
  }, `.seq (.declare "i" true (.lit (.bigint 3)))
       (.seq (.whileDo (.read "i") (.seq (.declare "last" false (.read "i"))
         (.assign "i" (.bin .sub (.read "last") (.lit (.bigint 1)))))) (.ret (.read "i")))`],
  ['Number loop with a BigInt bound', () => {
    let n = 1; while (n <= 4n) { n = n * 2; } return n;
  }, `.seq (.declare "n" true (.lit (.number (.ofInt 1))))
       (.seq (.whileDo (.bin .le (.read "n") (.lit (.bigint 4)))
          (.assign "n" (.bin .mul (.read "n") (.lit (.number (.ofInt 2)))))) (.ret (.read "n")))`],
  ['do while executes once and continues to test', () => {
    let x = false; do { x = !x; continue; } while (!x); return x;
  }, `.seq (.declare "x" true (.lit (.bool false)))
       (.seq (.doWhile (.seq (.assign "x" (.negated (.read "x"))) .continueLoop)
         (.negated (.read "x"))) (.ret (.read "x")))`],
  ['for continue updates, break exits, outer i is restored', () => {
    const i = 10n; let sum = 0n;
    for (let i = 0n; i < 6n; i = i + 1n) {
      if (i === 1n) continue;
      if (i === 4n) break;
      sum = sum + i;
    }
    return sum + i;
  }, `.seq (.declare "i" false (.lit (.bigint 10)))
       (.seq (.declare "sum" true (.lit (.bigint 0)))
       (.seq (.forLet "i" (.lit (.bigint 0)) (.bin .lt (.read "i") (.lit (.bigint 6)))
         (.bin .add (.read "i") (.lit (.bigint 1)))
         (.seq (.branch (.bin .strictEq (.read "i") (.lit (.bigint 1))) .continueLoop .skip)
         (.seq (.branch (.bin .strictEq (.read "i") (.lit (.bigint 4))) .breakLoop .skip)
           (.assign "sum" (.bin .add (.read "sum") (.read "i"))))))
         (.ret (.bin .add (.read "sum") (.read "i")))))`],
  ['break skips a throwing update', () => {
    for (let i = 0n; true; i = 1n / 0n) { break; }
  }, `.forLet "i" (.lit (.bigint 0)) (.lit (.bool true))
       (.bin .div (.lit (.bigint 1)) (.lit (.bigint 0))) .breakLoop`],
  ['continue reaches a throwing update', () => {
    for (let i = 0n; true; i = 1n / 0n) { continue; }
  }, `.forLet "i" (.lit (.bigint 0)) (.lit (.bool true))
       (.bin .div (.lit (.bigint 1)) (.lit (.bigint 0))) .continueLoop`],
  ['return unwinds nested loops', () => {
    while (true) { while (true) { return 7n; } } return 4n;
  }, `.seq (.whileDo (.lit (.bool true)) (.whileDo (.lit (.bool true))
       (.ret (.lit (.bigint 7))))) (.ret (.lit (.bigint 4)))`],
  ['loop header self reference', () => {
    for (let i = i; false; i = 0n) { break; }
  }, `.forLet "i" (.read "i") (.lit (.bool false)) (.lit (.bigint 0)) .breakLoop`],
  ['block locals expire', () => {
    { const localOnly = false; } return localOnly;
  }, `.seq (.block (.declare "localOnly" false (.lit (.bool false)))) (.ret (.read "localOnly"))`],
];

function observed(fn) {
  let result;
  try {
    result = fn();
  } catch (error) {
    if (error instanceof TypeError) return '.threw .typeError';
    if (error instanceof RangeError) return '.threw .rangeError';
    if (error instanceof ReferenceError) return '.threw .referenceError';
    throw error;
  }
  if (result === undefined) return '.returned .undefined';
  if (typeof result === 'boolean') return '.returned (.bool ' + result + ')';
  if (typeof result === 'bigint') return '.returned (.bigint (' + result + '))';
  assert.equal(typeof result, 'number');
  const data = new DataView(new ArrayBuffer(8));
  data.setFloat64(0, result);
  return '.returned (.number (.ofBits ' + data.getBigUint64(0) + '))';
}

test('strict local programs agree with Node on primitive results and exception kinds', t => {
  const checks = cases.map(([name, fn, tree]) =>
    '-- ' + name + '\nexample : (start (' + tree + ')).map (machine.run 160) = ' +
      'some ([' + observed(fn) + '], .done) := by decide');
  verify(t, ['import Leaner.Source', 'open Leaner.Source.Local',
    'set_option maxRecDepth 2048', ...checks].join('\n'));
});
