import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { executeFixture, translate, verify } from './support.mjs';

function read(name) {
  return readFileSync(new URL('../examples/' + name, import.meta.url), 'utf8');
}

test('the checked-in Lean module comes from the current TypeScript example', () => {
  assert.equal(translate(read('Quota.ts'), { namespace: 'Quota' }), read('Quota.lean'));
});

test('the numbers example reproduces the TypeScript rounding counterexample', async () => {
  const input = read('Numbers.ts');
  assert.equal(translate(input, { namespace: 'Numbers' }), read('Numbers.lean'));
  const example = await executeFixture(input);
  assert.equal(example.difference(Number.MAX_SAFE_INTEGER), 1);
  assert.equal(example.difference(3), 2);
  assert.equal(example.selfEqual(NaN), false);
  assert.equal(example.reciprocal(-0), -Infinity);
  assert.equal(example.sameZero(0), false);
});

test('the general quota bound holds for the fresh translation', t => {
  const code = translate(read('Quota.ts'), { namespace: 'Quota' });
  const proofs = read('Proofs.lean').replace(/^import Quota\s*$/m, '');
  // Pin the public statement independently. A weakening of the proposition
  // should break this test even if the new proof still builds.
  const log = verify(t, code + '\n' + proofs + `
example (budget : Int) (xs : List Quota.Request) (h : 0 ≤ budget) :
    0 ≤ Quota.allocate budget xs ∧ Quota.allocate budget xs ≤ budget :=
  Quota.allocate_bounds budget xs h
#print axioms Quota.allocate_bounds
`);
  if (log === null) return; // Lean is unavailable and the test is marked skipped.
  const match = /'Quota\.allocate_bounds' depends on axioms:\s*\[([^\]]*)\]/.exec(log);
  assert.ok(match, 'expected the axiom report for Quota.allocate_bounds');
  for (const name of match[1].split(',').map(x => x.trim())) {
    assert.ok(['propext', 'Classical.choice', 'Quot.sound'].includes(name), 'Unexpected axiom ' + name);
  }
});

test('record field binders cannot capture record types, even inside arrays', t => {
  const code = translate(`
    interface A { x: bigint }
    interface Data { A: bigint; children: A[]; value: A }
    const sample: Data = { A: 2n, children: [{x: 8n}], value: {x: 13n} };
    function get() { return sample.A + sample.value.x; }
  `, { namespace: 'Fields' });
  verify(t, code + '\nexample : Fields.get = 15 := by decide\n');
});

test('Lean keywords and built-in names are safe as data and bindings', t => {
  const code = translate(String.raw`
    const Int = 4n;
    const $a = 3n;
    const ts_u24_61 = 1n;
    function match(decide: bigint, ts_join1: bigint) {
      return Int + decide + ts_join1 + $a + ts_u24_61;
    }
    const proof = match(2n, 1n);
    const difficult = "\u0000\r\n\t\b\u2028\u007f";
    const control = difficult === "\x00\x0d\x0a\x09\x08\u2028\x7f";
  `);
  verify(t, code + `
example : Generated.proof = 11 := by decide
example : Generated.control = true := by decide
example : Generated.difficult.toList.map Char.toNat = [0,13,10,9,8,8232,127] := by decide
`);
});

test('nested folds, named records, updates, and lexical shadowing preserve values', t => {
  const code = translate(String.raw`
    type Money = bigint;
    type Point = { x: Money; y: Money };
    interface Pair { a: Point; b: Point }
    const origin: Point = { y: 0n, x: 0n };
    export const create = (x: bigint, y: bigint): Point => ({ x, y });
    const pairs: readonly Pair[] = [{a: origin, b: create(3n, 8n)}];
    function sum(groups: ReadonlyArray<readonly Pair[]>): Money {
      let result = 0n;
      for (const group of groups) {
        let row = 0n;
        for (const pair of group) {
          if (pair.a.x < pair.b.y) {
            const tmp = pair.b.x * pair.b.y;
            row += tmp;
          }
        }
        result += row;
      }
      return result;
    }
    function total() { return sum([pairs, [], pairs]); }
    function locals(ok: boolean) {
      let x = 1n, y = 2n;
      if (ok) {
        x += y;
        y *= x;
        { const x = 37n; y -= x; }
      } else {
        y += 1n;
        x = y - 3n;
      }
      return x * 100n + y;
    }
    function size(a: readonly bigint[]): number { return a.length; }
  `, { numbers: 'int' });
  verify(t, code + `
example : Generated.total = 48 := by decide
example : Generated.locals true = 269 := by decide
example : Generated.locals false = 3 := by decide
example : Generated.size [1, 2, 3] = 3 := by decide
example : Generated.sum [] = 0 := by decide
`);
});
