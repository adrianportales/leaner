import assert from 'node:assert/strict';
import { test } from 'node:test';
import { cases, account, inventory, paths } from './corpus/inventory.mjs';

test('W03 locks all seed inputs, their harnesses and independent expectations', () => {
  assert.equal(cases.length, 11);
  assert.equal(new Set(cases.map(c => c.id)).size, cases.length);
  for (const c of cases) {
    assert.match(c.revision, /^[a-f0-9]{40}$/);
    assert.equal(c.profile, 'pure-m0-v1');
    assert.ok(c.selection && c.expected.phase && c.clause && c.notice);
    for (const file of [c.original, c.license, ...c.dependencies]) {
      assert.ok(file.path);
      assert.match(file.sha256, /^[a-f0-9]{64}$/);
    }
    assert.throws(() => { c.expected.phase = 'wrong'; }, TypeError);
  }
  assert.equal(inventory.status, 'blocked');
  assert.equal(inventory.upstream.passed, 0);
  assert.equal(inventory.upstream.missing, 15);
  assert.equal(inventory.upstream.files, 10);
  assert.equal(inventory.upstream.completeFiles, 0);
  assert.equal(inventory.digest, 'dee136eb5cf2c61cdd25f55cd8a1ee488adddd81aa16cf525beb653359116c9a');
});

test('ordinary scripts need both variants and a partial run completes no file', () => {
  const variants = cases.find(c => c.original.path.endsWith('T8.js')).variants;
  assert.deepEqual(variants.map(v => v.mode), ['sloppy', 'strict']);
  const pass = variants.map(v => ({ id: v.id, status: 'pass' }));
  assert.deepEqual(account(variants, pass.slice(0, 1)), {
    files: 1, completeFiles: 0, applicable: 2, missing: 1, passed: 1, complete: false,
  });
  assert.equal(account(variants, pass).complete, true);
  assert.equal(account([], []).complete, false);
  assert.throws(() => account(variants, [pass[0], pass[0]]), /duplicate/);
  assert.throws(() => account(variants, [{ id: 'unknown', status: 'pass' }]), /unknown/);
  assert.throws(() => account(variants, [{ ...pass[0], status: 'maybe' }]), /status/);
  for (const status of ['skipped', 'unsupported', 'mismatch', 'harness-failure',
    'reference-failure', 'exhausted', 'quarantined']) {
    assert.equal(account(variants, [pass[0], { ...pass[1], status }]).complete, false);
  }
});

test('harness data and derived controls cannot raise upstream coverage', () => {
  const table = cases.find(c => c.kind === 'data');
  assert.equal(table.variants.length, 0);
  assert.deepEqual(table.deferred, { index: 20, reason: 'undefined requires coercion' });
  assert.deepEqual(cases.flatMap(c => c.checkLines?.length ?? []), [4, 6, 5, 8]);
  assert.equal(paths.length, 4);
  for (const lane of paths.slice(1)) {
    assert.equal(lane.plannedVectors, 133);
    assert.equal(lane.executed, 0);
    assert.throws(() => account(cases.flatMap(c => c.variants),
      [{ id: lane.id, status: 'pass' }]), /unknown/);
  }
});
