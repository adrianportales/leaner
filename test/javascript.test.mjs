import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { sha256 } from './baseline/observe.mjs';
import { expressions, words } from './test262/division.mjs';
import { translateJavaScript as translate, verify } from './support.mjs';

function value(v) {
  if (v === undefined) return '.undefined';
  if (v === null) return '.null';
  if (typeof v === 'boolean') return '(.bool ' + v + ')';
  if (typeof v === 'bigint') return '(.bigint (' + v + '))';
  if (typeof v === 'string') {
    const units = Array.from({ length: v.length }, (_, i) => v.charCodeAt(i));
    return '(.string [' + units + '])';
  }
  assert.equal(typeof v, 'number');
  const word = Buffer.alloc(8);
  word.writeDoubleBE(v);
  return '(.number (.ofBits 0x' + word.toString('hex') + '))';
}

function returned(v) { return '(.returned ' + value(v) + ')'; }

const observer = `
open Leaner.Source.Local
def result (s : Stmt) (fuel : Nat) : Option Event := do
  let initial ← start s
  let ([event], .done) := machine.run fuel initial | none
  return event
`;

// Only these trusted fixtures run on Node. Their exact text goes to Acorn,
// including any automatic semicolon insertion and strict-mode early errors.
test('generated strict functions match Node returns, faults and binding rules', async t => {
  const fixtures = [
    ['let a; a = x; a += 3n; return a;', 7n],
    ['var x; return x;', 42],
    ['return a; if (false) { var a = 5n; }'],
    ['return NaN; let NaN;'],
    ['{ const x = 1n; x++; }', 2n],
    ['let y = 0; { const x = 3; y = x; } return x + y;', 5],
    ['x = x ?? 11n; return x;', null],
    ['return x ?? 1n / 0n;', false],
    ['return x ?? 7n;'],
    ['return x === undefined && (null == x);'],
    ['return x > (1n / 0n); let y;', 1n],
    ['return y > (1n / 0n); let y;'],
    ['return (void x, !x ? -0 : +x);', null],
    ['return +x;', 123n],
    ['return ~((x & 255n) ^ (-1n << -2n));', 128n],
    ['return (x >> 33) >>> 0;', -4],
    ['return x < 9007199254740993n && x != 9007199254740993n;', 2 ** 53],
    ['return x || -Infinity;', NaN],
    ['let i = 0n; do { ++i; if (i === 3n) break; } while (i < x); return i;', 9n],
    ['let a = 0; for (let i = 0; i < x; i++) { if (i == 2) continue; a += i; } return a;', 5],
    ['for (;;) { if (!x) break; --x; } return x;', 2n],
    ['while (x) { x--; } return x;', 2],
    ['return\n 42;'],
    ['1n / 0n; return true;'],
    ['return x + 1n;', 1],
    ['return 2n ** -1n;'],
    ['return -1e-999;'],
    ['return null;'],
    ['return "🚀".length;'],
    ['return "\\ud800" + x;', '\udfff'],
    ['return x[1];', '🚀'],
    ['return x[2];', '🚀'],
    ['return x.length;', undefined],
    ['return x < "\\ue000";', '🚀'],
    ['return x <= "1.5";', 1n],
    ['return x == "0x10";', 16n],
    ['return x == "01";', '1'],
    ['return x - "0x10";', '3e1'],
    ['return +x;', '\ufeff-0\u2028'],
    ['return Number(x);', 9007199254740993n],
    ['return BigInt(x);', '  -9876543211234567890 '],
    ['return BigInt(x);', '1.0'],
    ['return BigInt(x);', 0.5],
    ['return BigInt(x);', null],
    ['return Number.isNaN(x);', 'NaN'],
    ['return Number.isSafeInteger(x);', 2 ** 53],
    ['return Object.is(+x, -0);', '-0'],
    ['return Object.is(x, NaN);', NaN],
    ['return typeof x;', null],
    ['return Boolean(x);', ''],
    ['return String(x);', 1e-7],
    ['return String(x);', Number.MIN_VALUE],
    ['return "value:" + x;', 1e21],
    ['return "value:" + x;', -0],
    ['return `item=${x} (${typeof x})`;', -10000000000000000001n],
    ['let undefined = x; return undefined;', 123n],
    ['const a = true; a ||= 1n / 0n; return a;'],
    ['let a = null; a ??= 3; a &&= x; return a;', false],
    ['try { return x / 0n; } catch { return 17n; }', 4n],
    ['try { throw x; } finally { return 1; }', 'lost'],
    ['try { return 0n; } finally { throw x; }', 'fail'],
    ['try { throw 0; } catch { var y = 1n; } finally { y += 2n; } return y;'],
    ['try { return 1; } finally { x++; }', 0],
    ['let seen = 0; for (var i = 0; i < 4; i++) { try { continue; } finally { ++seen; } } return seen;'],
    ['let i, n = 0; for (i = 0; i < 5; ++i, n += i) { if (i === 2) break; } return n;'],
    ['let n = 0; for (let i = 0, j = 3; i < j; ++i, --j) n += j; return n;'],
    ['for (;;) { try { return 42; } finally { break; } } return -1;'],
    ['try { 1n / 0n; } catch { throw null; }'],
  ];
  const source = fixtures.map(([body], i) => 'export function f' + i + '(x) {' + body + '}').join('\n');
  const module = await import('data:text/javascript;base64,' + Buffer.from(source).toString('base64'));
  let code = translate(source) + observer;
  for (const [i, [, ...args]] of fixtures.entries()) {
    const f = 'f' + i;
    let expected;
    try { expected = returned(module[f](...args)); }
    catch (e) {
      if (!(e instanceof Error)) expected = '(.threwValue ' + value(e) + ')';
      else {
        assert.ok([RangeError, ReferenceError, TypeError, SyntaxError].includes(e.constructor), e);
        expected = '(.threw .' + e.name[0].toLowerCase() + e.name.slice(1) + ')';
      }
    }
    code += 'example : result (Generated.' + f + ' [' + args.map(value) +
      ']) 200 = some ' + expected + ' := by decide +kernel\n';
  }
  verify(t, code);
});

test('step exhaustion preserves a resumable state, separate from completion', t => {
  verify(t, translate('export default () => { while (true) {} };') + observer + `
example : result (Generated.«default» []) 50 = none := by decide
`);
});

function pinned(file, digest) {
  const data = readFileSync(new URL('./test262/' + file + '.json', import.meta.url));
  assert.equal(sha256(data), digest);
  return JSON.parse(data);
}

test('compiled JavaScript replays the pinned division and conversion rows including undefined', t => {
  const conversions = pinned('conversions', '6283bec086e59894fae87317f416d448f57a48d8b644df81d946ba7ea7c07e38');
  const rows = expressions.map(([, expr, expected]) => [expr,
    Buffer.from(words[expected], 'hex').readDoubleBE()]);
  for (const [, input, signed, unsigned] of conversions) {
    rows.push([input + ' | 0', signed], [input + ' >>> 0', unsigned]);
  }
  assert.equal(rows.length, 144);
  const source = rows.map(([expr], i) => 'export const v' + i + ' = () => ' + expr + ';').join('\n');
  let code = translate(source) + observer;
  for (const [i, [, expected]] of rows.entries()) {
    code += 'example : result (Generated.v' + i + ' []) 3 = some ' +
      returned(expected) + ' := by decide +kernel\n';
  }
  verify(t, code);
});

test('exact-byte proofs reject changed source, instructions, parameter binding and export', t => {
  const formula = readFileSync(new URL('../examples/javascript/FormulaExample.lean', import.meta.url), 'utf8');
  const grant = readFileSync(new URL('../examples/javascript/Grant.lean', import.meta.url), 'utf8');
  const negate = readFileSync(new URL('../examples/javascript/Negate.lean', import.meta.url), 'utf8');
  for (const original of [formula, grant, negate]) {
    if (verify(t, original) === null) return;
  }
  for (const [original, from, to] of [
    [formula, '[101, 120', '[100, 120'],
    [formula, '.bin .mul', '.bin .sub'],
    [formula, '.binary .add', '.binary .sub'],
    [formula, '"compute42"', '"compute43"'],
    [grant, 'args[1]?', 'args[0]?'],
    [grant, '.bin .le', '.bin .lt'],
    [negate, '.negated', '.unary .bitNot'],
  ]) {
    const changed = original.replace(from, to);
    assert.notEqual(changed, original);
    const run = spawnSync(process.env.LEAN || 'lean', ['--stdin'], {
      env: { ...process.env, LEAN_PATH: resolve('.lake/build/lib/lean') },
      encoding: 'utf8', timeout: 60_000, input: changed,
    });
    assert.ifError(run.error);
    assert.equal(run.status, 1, from);
    assert.match(run.stdout + run.stderr, /error:.*(?:type mismatch|decide|failed)/i);
  }
});
