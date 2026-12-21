import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { cases } from './corpus/inventory.mjs';
import { bigintCases } from './test262/bigint-selection.mjs';

const cli = fileURLToPath(new URL('test262/reference.mjs', import.meta.url));

for (const suite of ['division', 'BigInt']) {
  test(`Test262 ${suite} reference rejects incomplete, changed and unapproved inputs before Docker`,
    t => checkReference(t, suite === 'BigInt'));
}

function checkReference(t, bigint) {
  const dir = mkdtempSync(join(tmpdir(), 'test262-missing-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const run = (...args) => {
    const options = bigint ? ['--bigint'] : [];
    const result = spawnSync(process.execPath, [cli, ...options, dir, ...args], { encoding: 'utf8' });
    assert.equal(result.status, 1, result.stderr);
    assert.equal(result.stderr, '');
    return JSON.parse(result.stdout);
  };
  const blocked = run();
  assert.equal(blocked.status, 'blocked');
  assert.equal(blocked.reason, 'missing-input');
  const selection = bigint ? bigintCases : cases.filter(c => c.checkLines);
  const variants = selection.flatMap(c => c.variants);
  assert.equal(variants.length, bigint ? 44 : 8);
  assert.deepEqual(blocked.results.map(r => r.id), variants.map(v => v.id));
  assert.ok(blocked.results.every(r => r.status === 'skipped'));
  assert.equal(blocked.counts.passed, 0);
  assert.equal(blocked.counts.completeFiles, 0);
  assert.equal(blocked.counts.complete, false);

  const { repository, revision, original } = selection[0];
  const file = join(dir, repository, revision, original.path);
  mkdirSync(dirname(file), { recursive: true });
  writeFileSync(file, '/* replaced */');
  const changed = run();
  assert.equal(changed.status, 'failed');
  assert.equal(changed.reason, 'invalid-input');
  assert.ok(changed.unverified.some(f => f.path === original.path && f.status === 'mismatch'));
  assert.equal(changed.counts.passed, 0);

  const image = join(dir, 'image.id');
  writeFileSync(image, 'sha256:' + '0'.repeat(64));
  const wrong = run(image);
  assert.equal(wrong.status, 'failed');
  assert.equal(wrong.reason, 'image-mismatch');
  assert.equal(wrong.counts.passed, 0);
}
