import assert from 'node:assert/strict';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { isAbsolute, join } from 'node:path';
import { test } from 'node:test';
import { measureQuota, summarize } from './baseline/latency.mjs';

test('latency requires a complete set of finite positive samples', () => {
  const samples = Array.from({ length: 30 }, (_, i) => 30 - i);
  assert.deepEqual(summarize(samples), { count: 30, medianMs: 15.5, p95Ms: 29, worstMs: 30 });
  assert.equal(samples[0], 30, 'keep invocation order');
  assert.equal(summarize([...samples, 31]).medianMs, 16);
  for (const bad of [[], samples.slice(1), ...[0, -1, NaN, Infinity, '5'].map(x => [x, ...samples])]) {
    assert.throws(() => summarize(bad));
  }
});

test('each timed CLI invocation must produce a fresh, pinned Quota translation', t => {
  const cwd = mkdtempSync(join(tmpdir(), 'leaner-latency-'));
  t.after(() => rmSync(cwd, { recursive: true, force: true }));
  const expected = readFileSync(new URL('../examples/Quota.lean', import.meta.url));
  function sample(index, bytes, status = 0) {
    return measureQuota(cwd, 'installed-cli', index, (cli, args, options) => {
      assert.equal(cli, 'installed-cli');
      assert.equal(options.cwd, cwd);
      assert.ok(isAbsolute(options.env.LEANER_TYPESCRIPT));
      assert.deepEqual(args.slice(0, 2), ['--namespace', 'Quota']);
      assert.match(args[2], /Quota\.ts$/);
      assert.equal(args[3], '-o');
      assert.equal(args.length, 5);
      if (bytes) writeFileSync(args[4], bytes);
      return { status, stdout: '', stderr: '' };
    });
  }

  assert.ok(sample(0, expected) > 0);
  assert.throws(() => sample(0, expected), /already exists/);
  assert.throws(() => sample(1), /ENOENT/);
  assert.throws(() => sample(2, 'wrong'), /digest mismatch/);
  assert.throws(() => sample(3, expected, 1), /exit 1/);
  assert.ok(sample(4, expected) > 0);
});
