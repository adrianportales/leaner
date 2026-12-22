import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { cases } from './corpus/inventory.mjs';
import { disposition, outcome } from './test262/reference-result.mjs';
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

const expected = 'c'.repeat(64);
const reply = (status = 'pass', overrides = {}) => ({
  status: 0, stderr: '',
  stdout: JSON.stringify({ node: 'v22.16.0', v8: '12.4', status, executedSha256: expected, ...overrides }) + '\n',
});

test('Docker access denied leaves scripts unexecuted and the selection blocked', () => {
  for (const proc of [
    { error: { code: 'ENOENT' } },
    { error: { code: 'EACCES' } },
    { status: 125 },
    { status: 126, stdout: '', stderr: 'docker: permission denied while trying to connect to the Docker daemon socket at unix:///var/run/docker.sock\n' },
  ]) {
    const skipped = outcome(proc, expected);
    assert.deepEqual(skipped, { status: 'skipped', reason: 'docker-unavailable' });
    assert.deepEqual(disposition([skipped, { status: 'skipped' }]),
      { status: 'blocked', reason: 'docker-unavailable' });
    assert.equal(disposition([outcome(reply('reference-failure'), expected), skipped]).status, 'failed');
  }
});

test('a successful reference requires a verified receipt for the exact script', () => {
  const passed = outcome(reply(), expected);
  assert.deepEqual(passed, { status: 'pass', node: 'v22.16.0', v8: '12.4', executedSha256: expected });
  assert.equal(disposition([passed]).status, 'passed');
  assert.equal(disposition([passed, { status: 'skipped' }]).status, 'failed');
  const harness = outcome(reply('harness-failure'), expected);
  assert.equal(harness.status, 'harness-failure');
  assert.equal(Object.hasOwn(harness, 'executedSha256'), false);
  const failure = outcome(reply('reference-failure'), expected);
  assert.equal(failure.status, 'reference-failure');
  assert.equal(failure.executedSha256, expected);
  for (const [proc, reason] of [
    [{ status: 126, stderr: 'worker executable refused' }, 'worker-failure'],
    [{ status: 1 }, 'worker-failure'],
    [{ status: 124 }, 'timeout'],
    [{ error: { code: 'ETIMEDOUT' } }, 'timeout'],
    [{ ...reply(), stdout: 'null\n' }, 'invalid-report'],
    [reply('pass', { executedSha256: 'd'.repeat(64) }), 'invalid-report'],
    [reply('pass', { node: 'v23.0.0' }), 'invalid-report'],
    [reply('pass', { v8: [] }), 'invalid-report'],
    [reply('unknown'), 'invalid-report'],
  ]) {
    assert.deepEqual(outcome(proc, expected), { status: 'exhausted', reason });
  }
});
