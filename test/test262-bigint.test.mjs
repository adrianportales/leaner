import assert from 'node:assert/strict';
import test from 'node:test';
import { compile, translate, translateJavaScript, verify } from './support.mjs';
import {
  abrupt, check, checkLean, integer, leanBatches, normal, returned, rows, verifyJavaScript,
} from './test262/bigint.mjs';

function nodeResults() {
  // Only the digest-checked, tracked expressions above can reach the evaluator.
  return rows.map(({ expr }, i) => {
    const run = Function('"use strict"; return ' + expr);
    try {
      return [i, run()];
    } catch (error) {
      if (error.constructor !== RangeError) throw error;
      return [i, 'RangeError'];
    }
  });
}

test('Test262 BigInt arithmetic and Number comparisons on Node.js', t => {
  check(rows, nodeResults());
  t.diagnostic(`1286 arithmetic, 152 comparisons and 12 RangeErrors, Node ${process.version}`);
});

function literal(token) {
  if (token.endsWith('n') || token === '(-1n)') return `(.lit (.bigint (${integer(token)})))`;
  const magnitude = token.replace(/^-/, '');
  const n = magnitude.startsWith('Number.') ? Number[magnitude.slice(7)] : Number(magnitude);
  assert.equal(Number.isNaN(n), magnitude === 'NaN');
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(token.startsWith('-') ? -n : n);
  return `(.lit (.number (.ofBits 0x${bits.toString('hex')})))`;
}

function machineExpr({ left, op, right }) {
  if (op === '**') return `(.powBigInt ${literal(left)} (${integer(right)}))`;
  // Reversing the comparison is safe here because both operands are literals.
  const [a, b] = op.startsWith('>') ? [right, left] : [left, right];
  const name = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'rem',
    '<': 'lt', '>': 'lt', '<=': 'le', '>=': 'le' }[op];
  return `(.bin .${name} ${literal(a)} ${literal(b)})`;
}

function leanChecks(selection, generated) {
  let source = 'import Leaner.Source.Local\n';
  if (generated) {
    source += translate(selection.map(({ expr }, i) => `export const v${i} = ${expr};`).join('\n'));
  }
  return source + leanBatches(selection, (row, i) =>
    generated ? returned(typeof row.expected, 'Generated.v' + i) : 'execute ' + machineExpr(row));
}

for (const path of ['machine', 'generated']) {
  test('Test262 BigInt arithmetic and Number comparisons on Lean ' + path, t => {
    const generated = path === 'generated';
    const selection = generated ? normal : rows;
    const log = verify(t, leanChecks(selection, generated));
    if (log === null) return;
    checkLean(selection, log);
    t.diagnostic('1286 arithmetic and 152 comparisons' + (generated ? '' : ' plus 12 RangeErrors') +
      ', evaluator and kernel');
  });
}

test('Test262 BigInt arithmetic and Number comparisons on Lean javascript', t => {
  verifyJavaScript(t, (batch, names) => translateJavaScript(batch.map(({ expr }, i) =>
    `export const ${names[i]} = () => ${expr};`).join('\n')));
});

test('generated comparisons agree with the machine for arbitrary Number and BigInt operands', t => {
  const code = translate(`
    export function lt(x: number, i: bigint) { return x < i; }
    export function le(x: number, i: bigint) { return x <= i; }
    export function gt(x: number, i: bigint) { return x > i; }
    export function ge(x: number, i: bigint) { return x >= i; }
    export function revLt(i: bigint, x: number) { return i < x; }
    export function revLe(i: bigint, x: number) { return i <= x; }
    export function revGt(i: bigint, x: number) { return i > x; }
    export function revGe(i: bigint, x: number) { return i >= x; }
  `);
  verify(t, 'import Leaner.Source.Operators\n' + code + `
open Leaner.Source
variable (x : JS.Number) (i : Int)
example : binary .lt (.number x) (.bigint i) = .ok (.bool (Generated.lt x i)) :=
  (mixed_order_agrees x i).1
example : binary .le (.number x) (.bigint i) = .ok (.bool (Generated.le x i)) :=
  (mixed_order_agrees x i).2.1
example : binary .lt (.bigint i) (.number x) = .ok (.bool (Generated.gt x i)) :=
  (mixed_order_agrees x i).2.2.1
example : binary .le (.bigint i) (.number x) = .ok (.bool (Generated.ge x i)) :=
  (mixed_order_agrees x i).2.2.2
example : binary .lt (.bigint i) (.number x) = .ok (.bool (Generated.revLt i x)) :=
  (mixed_order_agrees x i).2.2.1
example : binary .le (.bigint i) (.number x) = .ok (.bool (Generated.revLe i x)) :=
  (mixed_order_agrees x i).2.2.2
example : binary .lt (.number x) (.bigint i) = .ok (.bool (Generated.revGt i x)) :=
  (mixed_order_agrees x i).1
example : binary .le (.number x) (.bigint i) = .ok (.bool (Generated.revGe i x)) :=
  (mixed_order_agrees x i).2.1
`);
});

test('Leaner refuses each throwing BigInt expression before emitting code', () => {
  for (const { expr, id } of abrupt) {
    const result = compile('export const x = ' + expr + ';');
    assert.equal(result.ok, false, id);
    assert.equal(result.diagnostics[0].code, 'L100', id);
  }
});

test('BigInt replay detects lost rows, rounding, changed comparisons and wrong completions', () => {
  const results = nodeResults();
  assert.throws(() => check(rows, results.slice(1)), /missing or extra/);
  assert.throws(() => check(rows, results.with(1, results[0])), /identity/);
  const comparison = rows.findIndex(r => r.expr === 'NaN <= 0n');
  const fault = rows.findIndex(r => r.expected === 'RangeError');
  assert.throws(() => check(rows, results.with(0, [0, BigInt(Number(results[0][1]))])), /addition/);
  assert.throws(() => check(rows, results.with(comparison, [comparison, true])), /NaN/);
  assert.throws(() => check(rows, results.with(fault, [fault, 0n])), /division/);
});
