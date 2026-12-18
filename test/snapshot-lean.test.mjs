import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { readdirSync } from 'node:fs';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';

const cwd = fileURLToPath(new URL('..', import.meta.url));
const options = { cwd, encoding: 'utf8', windowsHide: true, maxBuffer: 65536, timeout: 120000 };

test('W05 wire inputs match the independently constructed byte inventory', () => {
  const summary = execFileSync(process.execPath, ['tests/w05/fixtures.mjs'], options);
  assert.equal(summary.trim(), '31 vectors checked 1fa81ac754008ec2ef384e7c055e9cace9684785c1a5aadcc496b225f4b14e23');
});

test('Lean independently decodes the entire W05 inventory', t => {
  const lean = process.env.LEAN || 'lean';
  const version = spawnSync(lean, ['--version'], options);
  if (version.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
    return t.skip('Install Lean to exercise the snapshot decoder');
  }
  assert.ifError(version.error);
  assert.equal(version.status, 0, version.stderr);
  assert.match(version.stdout, /version 4\.19\.0,/);
  const names = readdirSync(new URL('../tests/w05/', import.meta.url)).filter(f => f.endsWith('.wire')).sort();
  assert.equal(names.length, 31);
  const result = spawnSync(lean, [
    '--run', 'Leaner/Check/Decode.lean', ...names.map(f => 'tests/w05/' + f),
  ], options);
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  assert.equal(result.stderr, '');
  const rows = result.stdout.trimEnd().split(/\r?\n/);
  assert.equal(rows.length, names.length, result.stdout);
  for (const [i, name] of names.entries()) {
    assert.equal(rows[i], name.startsWith('ok-') ? 'accept' : 'reject', name);
  }
});
