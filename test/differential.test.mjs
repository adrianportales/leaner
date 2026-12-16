import assert from 'node:assert/strict';
import test from 'node:test';
import { executeFixture, translate, verify } from './support.mjs';

// Only execute this fixed fixture. No source supplied to the compiler by a user
// is imported or run by the test harness.
const source = String.raw`
export function adjust(value: bigint, weight: bigint, enabled: boolean): bigint {
  const scale = 9_007_199_254_740_993n;
  let next = value - weight * 2n;
  if (enabled) {
    if (next < 0n) return -next;
    next = next + scale;
  } else {
    next = reflect(next);
  }
  if (next > scale) next = next - scale;
  return next === 0n ? -1n : next;
}

function reflect(value: bigint): bigint {
  return 5n - value;
}

export function allowed(a: boolean, b: boolean, n: bigint): boolean {
  return !(a && b) && (n === 0n || (a !== b && n >= 2n));
}

export function label(text: string, loud: boolean): string {
  const prefix = loud ? "\u{1F680}\n" : "\t";
  return text === "x\\y" ? prefix + "✓" : "\"" + text + "\"" + prefix;
}

export function score(x: number, y: number): number {
  return x <= y ? 2 * (x - y) + 1 : y - x - 1;
}
`;

// Encode strings via scalar values so an escaping bug in the compiler cannot
// also affect the expected value. All numeric test cases stay in their model.
function leanValue(value) {
  switch (typeof value) {
    case 'string': {
      const chars = Array.from(value, c => `Char.ofNat ${c.codePointAt(0)}`);
      return `(String.mk [${chars.join(', ')}])`;
    }
    case 'boolean':
      return String(value);
    case 'number':
    case 'bigint':
      if (typeof value === 'number') assert.ok(Number.isSafeInteger(value));
      return `(${value} : Int)`;
    default:
      assert.fail('Unexpected result type ' + typeof value);
  }
}

test('translate the same program executed by Node and checked by Lean', async t => {
  const code = translate(source, { numbers: 'int', namespace: 'Differential' });
  const reference = await executeFixture(source);
  const examples = [];
  function compare(name, ...args) {
    const actual = `Differential.${name} ${args.map(leanValue).join(' ')}`;
    const expected = leanValue(reference[name](...args));
    examples.push(`example : ${actual} = ${expected} := by decide`);
  }

  for (const flag of [false, true]) {
    for (const x of [-9007199254740993n, -2n, 0n, 2n, 5n, 9007199254740993n]) {
      for (const w of [-1n, 0n, 1n]) compare('adjust', x, w, flag);
    }
    for (const other of [false, true]) {
      for (const n of [-1n, 0n, 1n, 2n, 3n]) compare('allowed', flag, other, n);
    }
    for (const text of ['', 'x\\y', 'a"\n', '猫🚀', 'e\u0301']) compare('label', text, flag);
  }
  for (const x of [-25, 0, 25]) {
    for (const y of [-25, 0, 25]) compare('score', x, y);
  }

  await t.test(`Lean agrees with Node on ${examples.length} evaluations`, t => {
    verify(t, code + '\n' + examples.join('\n') + '\n');
  });
});

test('integer mode is an abstraction even when every input is safe', async t => {
  const fixture = 'export function delta(x: number) { return (x + 2) - x; }';
  const { delta } = await executeFixture(fixture);
  assert.equal(delta(Number.MAX_SAFE_INTEGER), 1);
  const model = translate(fixture, { numbers: 'int' });
  verify(t, model + '\nexample : Generated.delta 9007199254740991 = 2 := by decide\n');
});
