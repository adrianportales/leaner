import assert from 'node:assert/strict';
import test from 'node:test';
import { compile, translate, verify } from './support.mjs';

test('the default mode translates annotated numbers to the JS runtime', () => {
  const src = 'export function delta(x: number): number { return (x + 2) - x; }';
  const code = translate(src);
  assert.equal(code, translate(src, { numbers: 'js' }));
  assert.match(code, /^import Leaner\.Runtime\.Number\n/);
  assert.match(code, /def «delta» \(«x» : _root_\.JS\.Number\) : _root_\.JS\.Number/);
  assert.match(code, /JS\.Number\.sub \(_root_\.JS\.Number\.add/);
  assert.doesNotMatch(code, /ASSUMPTION|number disabled/);
  assert.doesNotMatch(translate(src, { numbers: 'int' }), /import|JS\.Number/);
});

test('numerical declarations, projections and array length use the runtime only where required', () => {
  assert.doesNotMatch(translate('function twice(x: bigint) { return x + x; }'), /import|JS\.Number/);
  assert.doesNotMatch(translate('type Erased = number; const text = "_root_.JS.Number";'), /^import /m);
  const code = translate('interface V { xs: number[] } function count(a: boolean[]) { return a.length; }');
  assert.match(code, /List _root_\.JS\.Number/);
  assert.match(code, /JS\.Number\.ofNat \(List\.length/);
  assert.match(translate('interface V { value: number }'), /^import Leaner\.Runtime\.Number/);
  assert.doesNotMatch(translate('function size(a: bigint[]) { return a.length; }', { numbers: 'int' }), /import|JS\.Number/);
});

test('runtime references survive name collisions, folds, and state carried across branches', t => {
  const code = translate(`
    interface Number { amount: number }
    function compute(JS: Number[], flag: boolean): number {
      let total = 0;
      for (const record of JS) total += record.amount;
      let count = JS.length;
      if (flag) {
        total %= 4;
        count += 1;
      }
      return total / count;
    }
    const rows: Number[] = [{ amount: -3 }, { amount: -5 }];
    const negativeZero = Object.is(compute(rows, true), -0);
    const average = compute(rows, false);
    const noData = Number.isNaN(compute([], false));
  `);
  verify(t, code + `
example : Generated.negativeZero = true := by decide
example : Generated.average = JS.Number.ofInt (-4) := by decide
example : Generated.noData = true := by decide
`);
});

test('capture exact binary64 bits for literals, overflow, underflow, nearest-even ties and constants', () => {
  const constants = [
    ['0.1', '3fb999999999999a'], ['5e-324', '0000000000000001'],
    ['1e-1000', '0000000000000000'], ['1e1000', '7ff0000000000000'],
    ['9_007_199_254_740_993', '4340000000000000'], ['0x20_0000_0000_0003', '4340000000000002'],
    ['0b10', '4000000000000000'], ['0o10', '4020000000000000'],
    ['Infinity', '7ff0000000000000'], ['NaN', '7ff8000000000000'],
    ['Number.NaN', '7ff8000000000000'], ['Number.NEGATIVE_INFINITY', 'fff0000000000000'],
    ['Number.POSITIVE_INFINITY', '7ff0000000000000'], ['Number.EPSILON', '3cb0000000000000'],
    ['Number.MAX_VALUE', '7fefffffffffffff'], ['Number.MIN_VALUE', '0000000000000001'],
    ['Number.MIN_SAFE_INTEGER', 'c33fffffffffffff'], ['Number.MAX_SAFE_INTEGER', '433fffffffffffff'],
  ];
  for (const [src, bits] of constants) {
    const code = translate('export const x = ' + src + ';');
    assert.ok(code.includes('JS.Number.ofBits 0x' + bits), src + '\n' + code);
  }
  assert.match(translate('const n = -0;'), /JS\.Number\.neg \(_root_\.JS\.Number\.ofBits 0x0000000000000000\)/);
});

test('number operations use their JavaScript semantics, including NaN-sensitive comparisons', () => {
  const cases = [
    ['+', 'add'], ['-', 'sub'], ['*', 'mul'], ['/', 'div'], ['%', 'rem'],
    ['<', 'lt'], ['<=', 'le'], ['>', 'gt'], ['>=', 'ge'], ['===', 'strictEq'],
    ['&', 'bitAnd'], ['|', 'bitOr'], ['^', 'bitXor'], ['<<', 'shl'], ['>>', 'shr'], ['>>>', 'ushr'],
  ];
  for (const [op, name] of cases) {
    const code = translate('const cmp = (x: number, y: number) => x ' + op + ' y;');
    assert.ok(code.includes('JS.Number.' + name + ' «x» «y»'), op + '\n' + code);
  }
  assert.match(translate('const ne = (x: number) => x !== x;'), /!\(_root_\.JS\.Number\.strictEq/);
  assert.match(translate('const f = (x: number) => ~+x;'), /JS\.Number\.bitNot «x»/);
});

test('compound number assignments keep the whole operator', () => {
  const code = translate('function mix(x: number) { let y = x; y /= 2; y %= 3; y &= 15; y |= 2; y ^= 1; y <<= 4; y >>= 1; y >>>= 2; return y; }');
  for (const op of ['div', 'rem', 'bitAnd', 'bitOr', 'bitXor', 'shl', 'shr', 'ushr']) {
    assert.ok(code.includes('JS.Number.' + op + ' «y» '), op + '\n' + code);
  }
});

test('the checker resolves supported built-ins by symbol while respecting local shadowing', () => {
  const code = translate('function flags(x: number) { return Number.isNaN(x) || Number.isFinite(x) && Number.isInteger(x) && Number.isSafeInteger(x) && Object.is(x, -0); }');
  for (const op of ['isNaN', 'isFinite', 'isInteger', 'isSafeInteger', 'sameValue']) {
    assert.ok(code.includes('JS.Number.' + op + ' «x»'), op + '\n' + code);
  }
  const shadow = translate('interface Constants { MAX_VALUE: bigint } function f(Number: Constants, NaN: bigint, Infinity: bigint) { return Number.MAX_VALUE + NaN + Infinity; }');
  assert.doesNotMatch(shadow, /import|JS\.Number/);
  assert.match(shadow, /«Number»\.«MAX_VALUE»/);
  assert.match(translate('const Infinity = 0.5; const value = Infinity;'), /def «value» : _root_\.JS\.Number :=\n  «Infinity»/);
});

test('unsafe, unsupported, or approximated numeric operations fail closed', () => {
  for (const expr of [
    'Number("2")', 'isNaN(2)', 'Number.isFinite("1")', 'Object.is(0, 0n)',
    'Number.isNaN?.(0)', 'Object?.is(0, 1)', 'Number.parseFloat("2")',
    '2 ** 3', 'x & 1n', 'x >>> 1n', 'x / x', 'x % 0n', 'x ** -1n', 'x ** x', '"a" + 1',
    'x + 1', '1 - x', 'x === 0',
  ]) {
    const result = compile('const f = (x: bigint) => ' + expr + ';');
    assert.equal(result.ok, false, expr);
  }
  for (const expr of ['1 / 2', '5 % 2', '1 < 2n', '2n >= 1', '3 << 4', 'Number.MAX_VALUE', 'Object.is(0, -0)', 'Number.isNaN(0)', 'NaN']) {
    for (const numbers of ['int', 'reject']) assert.equal(compile('const v = ' + expr + ';', { numbers }).ok, false, expr);
  }
});
