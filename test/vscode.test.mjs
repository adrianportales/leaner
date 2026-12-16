import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { executeInlinedFixture, translate, verify } from './support.mjs';

const modulePath = new URL('../examples/vscode/uint.ts', import.meta.url);
const source = readFileSync(modulePath, 'utf8');
const generated = new URL('../examples/vscode/VSCodeUInt.lean', import.meta.url);

// Execute only this reviewed snapshot. A source change needs a deliberate review
// of the new pin before it is used as a JavaScript oracle.
function checkPin() {
  assert.equal(createHash('sha256').update(source).digest('hex'),
    '0b1102ade974b21bd46bd789027c2dd7959366202e9b87287b13be0a8cf3b05a');
}

test('Leaner translates the entire pinned VS Code module without rewriting it', () => {
  checkPin();
  const code = translate(source, { namespace: 'VSCode' });
  assert.equal(code, readFileSync(generated, 'utf8'));
});

test('VS Code integer conversions match tsc and Node at and between the cutoffs', async t => {
  checkPin();
  const ref = await executeInlinedFixture(source);
  assert.equal(ref.toUint32(2 ** 31), -(2 ** 31));
  assert.equal(ref.toUint32(2 ** 32 - 1), -1);
  assert.equal(ref.toUint32(2 ** 32), 2 ** 32 - 1);
  assert.equal(ref.toUint8(254.99), 254);
  assert.equal(ref.toUint8(NaN), 0);

  const view = new DataView(new ArrayBuffer(8));
  const bits = x => { view.setFloat64(0, x); return view.getBigUint64(0); };
  const numbers = [0, -0, Infinity, -Infinity, NaN, -1.5, -Number.MIN_VALUE,
    Number.MIN_VALUE, -Number.MAX_VALUE, Number.MAX_VALUE, 0.999, 254.99, 255.1];
  // Use adjacent representable values, even when adding 0.5 would miss a boundary.
  for (const x of [1, 255, 256, 2 ** 31 - 1, 2 ** 31, 2 ** 32 - 1, 2 ** 32]) {
    const word = bits(x);
    for (const offset of [-1n, 0n, 1n]) {
      view.setBigUint64(0, word + offset);
      numbers.push(view.getFloat64(0));
    }
    numbers.push(x - 0.5, x + 0.5);
  }
  for (let i = 0; i <= 255; i++) numbers.push(i);
  for (let i = 0; i < 128; i++) numbers.push(2 ** 31 + i * 16777216 + 0.375);

  const code = translate(source, { namespace: 'VSCode' });
  const log = verify(t, code + `
#eval do
  for word in "${numbers.map(bits).join(' ')}".splitOn " " do
    let x := JS.Number.ofBits word.toNat!
    IO.println s!"result {(VSCode.toUint8 x).toBits} {(VSCode.toUint32 x).toBits}"
`);
  if (log === null) return;
  const rows = [...log.matchAll(/^result (\d+) (\d+)\r?$/gm)];
  assert.equal(rows.length, numbers.length);
  for (const [index, x] of numbers.entries()) {
    assert.equal(BigInt(rows[index][1]), bits(ref.toUint8(x)), 'toUint8, bits ' + bits(x));
    assert.equal(BigInt(rows[index][2]), bits(ref.toUint32(x)), 'toUint32, bits ' + bits(x));
  }
  t.diagnostic(numbers.length * 2 + ' bit-exact comparisons with the pinned TypeScript module');
});
