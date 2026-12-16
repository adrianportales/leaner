import assert from 'node:assert/strict';
import test from 'node:test';
import { executeFixture, translate, verify } from './support.mjs';

// The TypeScript fixture goes through both compilers. Only Node supplies the
// expected answers. In particular, never use the Lean printer to encode them.
const numeric = {
  plus: 'x + y', minus: 'x - y', times: 'x * y', quotient: 'x / y', remainder: 'x % y',
  negative: '-x', positive: '+x',
};
const predicates = {
  smaller: 'x < y', atMost: 'x <= y', larger: 'x > y', atLeast: 'x >= y',
  equal: 'x === y', different: 'x !== y', same: 'Object.is(x, y)',
  nan: 'Number.isNaN(x)', finite: 'Number.isFinite(x)',
  integer: 'Number.isInteger(x)', safe: 'Number.isSafeInteger(x)',
};
const operations = { ...numeric, ...predicates };
const source = Object.entries(operations).map(([name, expr]) => {
  const result = name in numeric ? 'number' : 'boolean';
  return `export function ${name}(x: number, y: number): ${result} { return ${expr}; }`;
}).join('\n') + `
  export function delta(x: number): number { return (x + 2) - x; }
  export function constants(): number[] {
    return [0, -0, 0.1, 1_000.25, -1e-4000, 1e400, 5e-324, 2.2250738585072014e-308,
      1.7976931348623157e308, 9_007_199_254_740_993, 0x2000_0000_0000_01, 0b1011, 0o75,
      Infinity, -Infinity, Number.POSITIVE_INFINITY, Number.NEGATIVE_INFINITY,
      Number.MAX_VALUE, Number.MIN_VALUE, Number.EPSILON, Number.MIN_SAFE_INTEGER,
      Number.MAX_SAFE_INTEGER];
  }
  export function bothNaN(): boolean { return Number.isNaN(NaN) && Number.isNaN(Number.NaN); }
  export function scaled(xs: readonly number[], divisor: number): number {
    let total = -0;
    for (const x of xs) {
      if (Number.isFinite(x)) total += x;
    }
    total /= xs.length;
    total %= divisor;
    return total;
  }
`;

const view = new DataView(new ArrayBuffer(8));
function bits(x) {
  view.setFloat64(0, x);
  return view.getBigUint64(0);
}
function number(word) {
  view.setBigUint64(0, word);
  return view.getFloat64(0);
}

test('the Lean kernel checks binary64 literal encodings and arithmetic edge cases', async t => {
  const code = translate(source);
  const reference = await executeFixture(source);
  const input = x => Array.isArray(x) ? `[${x.map(input)}]` : `(JS.Number.ofBits ${bits(x)})`;
  const examples = [
    `example : Generated.constants.map JS.Number.toBits = [${reference.constants().map(bits)}] := by decide`,
    `example : Generated.bothNaN = ${reference.bothNaN()} := by decide`,
  ];
  for (const [op, ...args] of [
    ['delta', Number.MAX_SAFE_INTEGER], ['plus', 0.1, 0.2], ['quotient', 1, -0],
    ['times', Number.MAX_VALUE, 2], ['remainder', -4, 2], ['smaller', NaN, 0],
    ['same', -0, 0], ['equal', NaN, NaN], ['quotient', 0, 0],
    ['scaled', [], 2], ['scaled', [-0, NaN], 2], ['scaled', [-11, Infinity, 1], 2],
  ]) {
    const actual = `(Generated.${op} ${args.map(input).join(' ')})`;
    const expected = reference[op](...args);
    const claim = typeof expected === 'boolean' ? `${actual} = ${expected}`
      : Number.isNaN(expected) ? `JS.Number.isNaN ${actual} = true`
      : `JS.Number.toBits ${actual} = ${bits(expected)}`;
    examples.push(`example : ${claim} := by decide`);
  }
  verify(t, code + '\n' + examples.join('\n') + '\n');
});

function extraPairs() {
  const tiny = Number.MIN_VALUE;
  const pairs = [
    // Halfway cases rounding toward both neighbors, including across the
    // normal/subnormal and finite/infinite boundaries.
    [1, 2 ** -53], [1 + Number.EPSILON, 2 ** -53],
    [tiny, 0.5], [-tiny, 0.5], [3 * tiny, 2], [-3 * tiny, 2],
    [2 ** -1022, 1 - 2 ** -53], [Number.MAX_VALUE, 2 ** 970],
    [Number.MAX_VALUE, 2 ** 970 - 2 ** 917], [-5.5, 2], [0.1, 0.2],
  ].map(pair => pair.map(bits));

  // Fixed xorshift64 seed gives reproducible coverage across the exponent range.
  let state = 0x2f9b_4a6d_2c13_7e59n;
  function next() {
    state ^= BigInt.asUintN(64, state << 13n);
    state ^= state >> 7n;
    state ^= BigInt.asUintN(64, state << 17n);
    return state;
  }
  for (let i = 0; i < 128; i++) pairs.push([next(), next()]);
  return pairs;
}

test('binary64 operations agree with Node across ordered boundary pairs and random bits', async t => {
  const code = translate(source);
  const reference = await executeFixture(source);
  const normal = 2 ** -1022;
  const edges = [
    0, 1, 2, 1.5, Number.MIN_VALUE, normal - Number.MIN_VALUE, normal,
    Number.EPSILON, Number.MAX_SAFE_INTEGER, 2 ** 53, Number.MAX_VALUE, Infinity,
  ].flatMap(x => [bits(x), bits(-x)]);
  edges.push(0x7ff8_0000_0000_0000n, 0xfff0_0000_0000_0001n); // distinct NaN encodings
  const additional = extraPairs();
  const inputs = edges.flatMap(x => edges.map(y => [x, y])).concat(additional);
  const names = Object.keys(operations);
  const outputs = names.map(name => name in numeric
    ? `JS.Number.toBits (Generated.${name} x y)`
    : `(if Generated.${name} x y then 1 else 0)`);

  // Use the Lean evaluator for the wider sample. Each row is a sequence of
  // decimal words, parsed as BigInts so comparison retains all 64 bits.
  const log = verify(t, code + `
private def checkPairs (pairs : List (Nat × Nat)) : IO Unit := do
  for (a, b) in pairs do
    let x := JS.Number.ofBits a
    let y := JS.Number.ofBits b
    let row : List Nat := [${outputs.join(',\n      ')}]
    IO.println s!"row {row}"
private def edges : List Nat := [${edges}]
#eval checkPairs (edges.flatMap fun a => edges.map fun b => (a, b))
#eval checkPairs [${additional.map(([a, b]) => `(${a},${b})`)}]
`);
  if (log === null) return;
  const rows = [...log.matchAll(/^row \[([0-9, ]+)\]$/gm)];
  assert.equal(rows.length, inputs.length);
  for (const [i, [a, b]] of inputs.entries()) {
    const row = rows[i][1].split(',').map(BigInt);
    assert.equal(row.length, names.length);
    for (const [j, name] of names.entries()) {
      const expected = reference[name](number(a), number(b));
      const label = `${name} with input bits 0x${a.toString(16)}, 0x${b.toString(16)}`;
      // NaN payloads are not observable by these operations. Preserve signed
      // zeros, subnormals, and all other non-NaN values bit for bit.
      if (Number.isNaN(expected)) assert.ok(Number.isNaN(number(row[j])), label);
      else assert.equal(row[j], typeof expected === 'boolean' ? BigInt(expected) : bits(expected), label);
    }
  }
  t.diagnostic(`${inputs.length} pairs × ${names.length} operations = ${inputs.length * names.length} comparisons`);
});
