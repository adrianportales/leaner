import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { sha256 } from './baseline/observe.mjs';
import { cases } from './corpus/inventory.mjs';
import { translate, verify } from './support.mjs';

const table = cases.find(c => c.original.path === 'harness/byteConversionValues.js');
const bytes = readFileSync(new URL('./test262/conversions.json', import.meta.url));
assert.equal(sha256(bytes), '6283bec086e59894fae87317f416d448f57a48d8b644df81d946ba7ea7c07e38');
const rows = JSON.parse(bytes);
assert.equal(rows.length, table.expected.rows);
assert.deepEqual(rows[table.deferred.index], [20, 'undefined', 0, 0]);

function bits(value) {
  const word = Buffer.alloc(8);
  word.writeDoubleBE(value);
  return word.readBigUInt64BE();
}

// Keep the upstream index, including the gap at the nonnumeric row.
// Signed zero, NaN and infinities would not survive ordinary JSON numbers.
const vectors = rows.flatMap(([index, literal, int32, uint32], i) => {
  assert.equal(index, i);
  if (index === table.deferred.index) return [];
  const input = Number(literal);
  assert.equal(Number.isNaN(input), literal === 'NaN');
  return [{ index, input, signed: bits(int32), unsigned: bits(uint32) }];
});
assert.equal(vectors.length * 2, 110);

function check(results) {
  assert.equal(results.length, vectors.length, 'missing or extra conversion rows');
  for (const [i, { index, input, signed, unsigned }] of vectors.entries()) {
    const [row, x, left, right] = results[i];
    assert.equal(row, index, 'conversion row identity at position ' + i);
    assert.equal(x, bits(input), 'input bits at row ' + index);
    assert.equal(left, signed, 'Int32 at row ' + index);
    assert.equal(right, unsigned, 'Uint32 at row ' + index);
  }
}

function nodeResults() {
  return vectors.map(({ index, input: x }) => [index, bits(x), bits(x | 0), bits(x >>> 0)]);
}

test('Test262 numeric conversions on Node.js', t => {
  check(nodeResults());
  // Check the typed-array use of the same harness table independently.
  check(vectors.map(({ index, input: x }) =>
    [index, bits(x), bits(Int32Array.of(x)[0]), bits(Uint32Array.of(x)[0])]));
  t.diagnostic(`55 Int32 and 55 Uint32, Node ${process.version}. Row 20 (undefined) is outside the numeric input relation.`);
});

const source = `
export function signed(x: number): number { return x | 0; }
export function unsigned(x: number): number { return x >>> 0; }
`;

// Require a complete run of each statement. Rejection, an exception or
// a residual state cannot supply a Number for the comparison.
const machine = `import Leaner.Source.Local
open Leaner.Source.Local

def execute (op : Leaner.Source.BinOp) (x : JS.Number) : Option JS.Number := do
  let s ← start (.ret (.bin op (.lit (.number x)) (.lit (.number .zero))))
  let ([.returned (.number n)], .done) := machine.run 3 s | none
  some n

def convert (x : JS.Number) : Option (JS.Number × JS.Number) := do
  return (← execute .bitOr x, ← execute .ushr x)
`;

const primitive = `import Leaner.Runtime.Number
def convert (x : JS.Number) : Option (JS.Number × JS.Number) :=
  some (.ofInt x.toInt32, .ofNat x.toUint32)
`;

function generated() {
  // Link these exact generated definitions to complete machine traces for
  // arbitrary Number inputs. Both paths use the shared binary64 runtime.
  return 'import Leaner.Source.Local\n' + translate(source) + `
open Leaner.Source.Local

theorem signed_agrees (x : JS.Number) :
    Observes (.ret (.bin .bitOr (.lit (.number x)) (.lit (.number .zero))))
      [.returned (.number (Generated.signed x))] :=
  (observes_iff ..).mpr ⟨3, rfl⟩

theorem unsigned_agrees (x : JS.Number) :
    Observes (.ret (.bin .ushr (.lit (.number x)) (.lit (.number .zero))))
      [.returned (.number (Generated.unsigned x))] :=
  (observes_iff ..).mpr ⟨3, rfl⟩

def convert (x : JS.Number) : Option (JS.Number × JS.Number) :=
  some (Generated.signed x, Generated.unsigned x)
`;
}

function leanChecks(header) {
  const checks = vectors.map(({ index, input, signed, unsigned }) => {
    const x = `(JS.Number.ofBits ${bits(input)})`;
    return `#eval observe ${index} ${x}
example : convert ${x} = some (.ofBits ${signed}, .ofBits ${unsigned}) := by decide +kernel`;
  });
  return header + `
def observe (index : Nat) (x : JS.Number) : IO Unit := do
  let some (a, b) := convert x | throw (IO.userError s!"incomplete conversion at row {index}")
  IO.println s!"row {index} {x.toBits} {a.toBits} {b.toBits}"

` + checks.join('\n');
}

for (const [path, header] of [['primitive', () => primitive], ['machine', () => machine], ['generated', generated]]) {
  test('Test262 numeric conversions on Lean ' + path, t => {
    const log = verify(t, leanChecks(header()));
    if (log === null) return;
    check(log.trim().split(/\r?\n/).map(line => {
      const match = line.match(/^row (\d+) (\d+) (\d+) (\d+)$/);
      assert.ok(match, 'unexpected Lean output: ' + line);
      return [Number(match[1]), ...match.slice(2).map(BigInt)];
    }));
    t.diagnostic('55 Int32 and 55 Uint32, evaluator and kernel');
  });
}

test('row 20 coercions on Node and the machine are separate from the 110 numeric checks', t => {
  const [, , signed, unsigned] = rows[table.deferred.index];
  assert.equal(undefined | 0, signed);
  assert.equal(undefined >>> 0, unsigned);
  verify(t, `import Leaner.Source.Local
open Leaner.Source.Local
example : Observes (.ret (.bin .bitOr (.lit .undefined) (.lit (.number .zero))))
    [.returned (.number (.ofBits ${bits(signed)}))] := (observes_iff ..).mpr ⟨3, by decide +kernel⟩
example : Observes (.ret (.bin .ushr (.lit .undefined) (.lit (.number .zero))))
    [.returned (.number (.ofBits ${bits(unsigned)}))] := (observes_iff ..).mpr ⟨3, by decide +kernel⟩
`);
});

test('the conversion observer rejects lost rows, changed inputs and incorrect results', () => {
  const results = nodeResults();
  assert.throws(() => check(results.slice(1)), /missing or extra/);
  assert.throws(() => check(results.with(1, results[0])), /row identity/);
  // A lost -0 input is invisible from the converted values alone.
  const zero = results.findIndex(([index]) => index === 22);
  assert.throws(() => check(results.with(zero, results[zero].with(1, bits(0)))), /input bits at row 22/);
  const boundary = results[5];
  assert.throws(() => check(results.with(5, boundary.with(2, boundary[3]))), /Int32 at row 5/);
  assert.throws(() => check(results.with(5, boundary.with(3, boundary[2]))), /Uint32 at row 5/);
});
