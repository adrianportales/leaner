import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { translate, verify } from './support.mjs';

function pinned(name, digest) {
  const bytes = readFileSync(new URL('./node-buffer/' + name, import.meta.url));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), digest, name);
  return bytes.toString('utf8');
}

test('Node Buffer integer assertions agree with native reads and generated Lean', t => {
  const cases = JSON.parse(pinned('assertions.json',
    '93c60c28719a134a544ba4ddb00bf134a101755a70f80ba832e853c3dab585ee'));
  const source = pinned('readers.ts',
    '2d6ec227b3c5e7f96ef866029f75d40ec0e2b8cb1a4cf930a33a8010ebaf9e95');
  const checks = [];
  const readers = new Set();
  for (const [kind, count] of [['Int', 42], ['UInt', 30]]) {
    assert.equal(cases[kind].length, count);
    for (const [line, method, hex, offset, width, expected] of cases[kind]) {
      const label = `test-buffer-read${kind.toLowerCase()}.js:${line}`;
      const buffer = Buffer.from(hex, 'hex');
      const variable = method === 'read' + kind + 'LE' || method === 'read' + kind + 'BE';
      const actual = variable ? buffer[method](offset, width) : buffer[method](offset);
      assert.equal(actual, expected, label);

      const reader = 'read' + kind + width * 8 + (width === 1 ? '' : method.slice(-2));
      readers.add(reader);
      const bytes = buffer.subarray(offset, offset + width);
      assert.equal(bytes.length, width);
      const args = Array.from(bytes, b => `(JS.Number.ofNat ${b})`).join(' ');
      // Expectations come directly from the assertion, never from the native read.
      checks.push(`-- ${label}
example : Generated.${reader} ${args} = JS.Number.ofInt (${expected}) := by decide`);
    }
  }
  assert.equal(readers.size, 22);
  const code = translate(source);
  const log = verify(t, code + '\n' + checks.join('\n') + '\n#eval IO.println "buffer checks complete"');
  if (log === null) return;
  assert.equal(log.trim(), 'buffer checks complete');
  t.diagnostic(`${checks.length} original numeric assertions, ${readers.size} generated readers, ${process.version}`);
});
