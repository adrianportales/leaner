// Use only the pinned table. The original Test262 scripts are separate
// reference inputs and never reach the generated-code tests.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { sha256 } from '../baseline/observe.mjs';
import { verify } from '../support.mjs';
import { bigintCases } from './bigint-selection.mjs';

const bytes = readFileSync(new URL('bigint.json', import.meta.url));
assert.equal(sha256(bytes), '9a09ef64b031e9598b6617be0a7894cfc2772b10347b181678684df1d54d01b2');
const groups = JSON.parse(bytes);
assert.deepEqual(Object.keys(groups), bigintCases.map(c => c.original.path));

export function integer(token) {
  if (token === '(-1n)') return -1n;
  if (token.startsWith('-')) return -integer(token.slice(1));
  return BigInt(token.slice(0, -1));
}

// Preserve repeated upstream assertions. Index within the file is one-based.
export const rows = Object.entries(groups).flatMap(([path, group]) =>
  group.map(([left, op, right, expected], i) => ({
    id: path + '#' + (i + 1), left, op, right, expr: left + ' ' + op + ' ' + right,
    expected: expected.endsWith('n') ? integer(expected) :
      expected === 'RangeError' ? expected : expected === 'true',
  })));
export const normal = rows.filter(row => row.expected !== 'RangeError');
export const abrupt = rows.filter(row => row.expected === 'RangeError');
assert.equal(rows.length, 1450);
assert.equal(normal.filter(row => typeof row.expected === 'bigint').length, 1286);
assert.equal(normal.filter(row => typeof row.expected === 'boolean').length, 152);
assert.equal(abrupt.length, 12);

export function check(selection, results) {
  assert.equal(results.length, selection.length, 'missing or extra results');
  for (const [i, { id, expected, expr }] of selection.entries()) {
    assert.equal(results[i][0], i, 'result identity at ' + id);
    assert.equal(results[i][1], expected, id + ' ' + expr);
  }
}

export function checkLean(selection, log) {
  check(selection, log.trim().split(/\r?\n/).map(line => {
    const match = line.match(/^(\d+) (-?\d+n|true|false|RangeError)$/);
    assert.ok(match, 'unexpected Lean output: ' + line);
    const [, index, token] = match;
    return [Number(index), token.endsWith('n') ? integer(token) :
      token === 'RangeError' ? token : token === 'true'];
  }));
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

export function returned(type, term) {
  const tag = type === 'bigint' ? 'bigint' : 'bool';
  return `some (.returned (.${tag} (${term})))`;
}

const kernelBatchSize = 24;

export function leanBatches(selection, observe, offset = 0) {
  let source = observer;
  // Bound reduction depth and check the same complete traces in the kernel.
  for (let start = 0; start < selection.length; start += kernelBatchSize) {
    const batch = 'batch' + (offset + start);
    const actual = [], oracle = [];
    for (const [j, row] of selection.slice(start, start + kernelBatchSize).entries()) {
      const i = offset + start + j;
      const type = typeof row.expected;
      const result = observe(row, i);
      actual.push(`(${i}, ${result})`);
      const expected = row.expected === 'RangeError' ? 'some (.threw .rangeError)' : returned(type, row.expected);
      oracle.push(`(${i}, ${expected})`);
    }
    source += `
def ${batch} : List (Nat × Option Event) := [${actual.join(',\n')}]
#eval report ${batch}
example : ${batch} = [${oracle.join(',\n')}] := by decide +kernel
`;
  }
  return source;
}

function javascriptChecks(selection, source, offset) {
  return source + `
open Leaner.Source.Local
def call (s : Stmt) : Option Event := do
  let initial ← start s
  let ([event], .done) := machine.run 3 initial | none
  return event
` + leanBatches(selection, (_, i) => 'call (Generated.v' + i + ' [])', offset);
}

export function verifyInGroups(t, emit) {
  // Bound each Lean process to 13 complete kernel batches. Keep global row
  // and batch indices so repeated assertions retain their original positions.
  const size = 13 * kernelBatchSize;
  const logs = [];
  for (let offset = 0; offset < rows.length; offset += size) {
    const batch = rows.slice(offset, offset + size);
    const log = verify(t, emit(batch, offset));
    if (log === null) return;
    logs.push(log.trimEnd());
  }
  checkLean(rows, logs.join('\n'));
  t.diagnostic('1286 arithmetic and 152 comparisons plus 12 RangeErrors, evaluator and kernel');
}

export function verifyJavaScript(t, emit) {
  return verifyInGroups(t, (batch, offset) => {
    const names = batch.map((_, i) => 'v' + (offset + i));
    return javascriptChecks(batch, emit(batch, names), offset);
  });
}
