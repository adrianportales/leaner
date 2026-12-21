import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { sha256 } from './baseline/observe.mjs';
import { compile, translate, translateJavaScript, verify } from './support.mjs';
import { bigintCases } from './test262/bigint-selection.mjs';

const bytes = readFileSync(new URL('test262/bigint.json', import.meta.url));
assert.equal(sha256(bytes), '9a09ef64b031e9598b6617be0a7894cfc2772b10347b181678684df1d54d01b2');
const groups = JSON.parse(bytes);
assert.deepEqual(Object.keys(groups), bigintCases.map(c => c.original.path));

function integer(token) {
  if (token === '(-1n)') return -1n;
  if (token.startsWith('-')) return -integer(token.slice(1));
  return BigInt(token.slice(0, -1));
}

// Preserve repeated upstream assertions. Index within the file is one-based.
const rows = Object.entries(groups).flatMap(([path, group]) =>
  group.map(([left, op, right, expected], i) => ({
    id: path + '#' + (i + 1), left, op, right, expr: left + ' ' + op + ' ' + right,
    expected: expected.endsWith('n') ? integer(expected) :
      expected === 'RangeError' ? expected : expected === 'true',
  })));
const normal = rows.filter(row => row.expected !== 'RangeError');
const abrupt = rows.filter(row => row.expected === 'RangeError');
assert.equal(normal.filter(row => typeof row.expected === 'bigint').length, 1286);
assert.equal(normal.filter(row => typeof row.expected === 'boolean').length, 152);
assert.equal(abrupt.length, 12);

function check(selection, results) {
  assert.equal(results.length, selection.length, 'missing or extra results');
  for (const [i, { id, expected, expr }] of selection.entries()) {
    assert.equal(results[i][0], i, 'result identity at ' + id);
    assert.equal(results[i][1], expected, id + ' ' + expr);
  }
}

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

const observer = `
open Leaner.Source.Local

def execute (e : Expr) : Option Event := do
  let s ← start (.ret e)
  let ([event], .done) := machine.run 3 s | none
  return event

def report (results : List (Nat × Option Event)) : IO Unit := do
  for (i, result) in results do
    match result with
    | some (.returned (.bigint n)) => IO.println s!"{i} {n}n"
    | some (.returned (.bool b)) => IO.println s!"{i} {b}"
    | some (.threw .rangeError) => IO.println s!"{i} RangeError"
    | _ => throw (IO.userError s!"unexpected completion at {i}")
`;

function returned(type, term) {
  const tag = type === 'bigint' ? 'bigint' : 'bool';
  return `some (.returned (.${tag} (${term})))`;
}

function leanChecks(selection, generated, javascript) {
  let source = 'import Leaner.Source.Local\n';
  if (generated) {
    source += translate(selection.map(({ expr }, i) => `export const v${i} = ${expr};`).join('\n'));
  }
  if (javascript) {
    source = translateJavaScript(selection.map(({ expr }, i) =>
      `export const v${i} = () => ${expr};`).join('\n'));
    source += `
open Leaner.Source.Local
def call (s : Stmt) : Option Event := do
  let initial ← start s
  let ([event], .done) := machine.run 3 initial | none
  return event
`;
  }
  source += observer;
  // Bound reduction depth and check the same complete traces in the kernel.
  for (let start = 0; start < selection.length; start += 24) {
    const actual = [], oracle = [];
    for (const [j, row] of selection.slice(start, start + 24).entries()) {
      const i = start + j;
      const type = typeof row.expected;
      const result = javascript ? 'call (Generated.v' + i + ' [])' : generated ? returned(type, 'Generated.v' + i) : 'execute ' + machineExpr(row);
      actual.push(`(${i}, ${result})`);
      const expected = row.expected === 'RangeError' ? 'some (.threw .rangeError)' : returned(type, row.expected);
      oracle.push(`(${i}, ${expected})`);
    }
    source += `
def batch${start} : List (Nat × Option Event) := [${actual.join(',\n')}]
#eval report batch${start}
example : batch${start} = [${oracle.join(',\n')}] := by decide +kernel
`;
  }
  return source;
}

for (const path of ['machine', 'generated', 'javascript']) {
  test('Test262 BigInt arithmetic and Number comparisons on Lean ' + path, t => {
    const generated = path === 'generated';
    const selection = generated ? normal : rows;
    const log = verify(t, leanChecks(selection, generated, path === 'javascript'));
    if (log === null) return;
    check(selection, log.trim().split(/\r?\n/).map(line => {
      const match = line.match(/^(\d+) (-?\d+n|true|false|RangeError)$/);
      assert.ok(match, 'unexpected Lean output: ' + line);
      const [, index, token] = match;
      return [Number(index), token.endsWith('n') ? integer(token) :
        token === 'RangeError' ? token : token === 'true'];
    }));
    t.diagnostic('1286 arithmetic and 152 comparisons' + (generated ? '' : ' plus 12 RangeErrors') +
      ', evaluator and kernel');
  });
}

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
