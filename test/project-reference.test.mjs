import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { cases } from './project/cases.mjs';
import { reference } from './project/reference.mjs';

const expected = JSON.parse(readFileSync(new URL('project/expected.json', import.meta.url), 'utf8'));
const hash = bytes => createHash('sha256').update(bytes).digest('hex');

test('the disk compiler reproduces the frozen W06 inputs, diagnostics and ordered writes', () => {
  assert.equal(cases.length, 12);
  assert.deepEqual(cases.map(item => item.name), Object.keys(expected));
  for (const item of cases) {
    const { inputSha256, outputs, diagnostics, emitSkipped } = expected[item.name];
    assert.equal(hash(JSON.stringify(item)), inputSha256, item.name);
    const writes = outputs.map(({ path, sources, text, sha256 }) => {
      const bytes = Buffer.from(text, 'utf8');
      assert.equal(hash(bytes), sha256, path);
      return { path, sources, bytes: bytes.toString('hex') };
    });
    assert.deepEqual(reference(item), { outputs: writes, diagnostics, emitSkipped }, item.name);
  }
});
