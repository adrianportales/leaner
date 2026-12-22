// Each raw test runs as a separate Script, with no harness or source rewriting.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import test from 'node:test';

const root = process.env.TEST262_ROOT
  ? join(process.env.TEST262_ROOT, 'test/language/comments')
  : fileURLToPath(new URL('upstream/', import.meta.url));
const manifest = readFileSync(new URL('upstream/SHA256SUMS', import.meta.url), 'utf8');
const supported = new Set([
  'not-empty', 'line-terminator-carriage-return', 'line-terminator-line-separator',
  'line-terminator-paragraph-separator', 'preceding-empty-statement',
  'preceding-hashbang', 'preceding-line-comment', 'preceding-multi-line-comment',
  'preceding-whitespace',
]);
const selected = new Set();
for (const line of manifest.trim().split('\n')) {
  const [digest, path] = line.split('  ');
  const file = join(root, path);
  const source = readFileSync(file);
  assert.equal(createHash('sha256').update(source).digest('hex'), digest, path);
  const metadata = source.toString().match(/\/\*---([\s\S]*?)---\*\//)[1];
  const name = path.slice('hashbang/'.length, -3);
  if (!supported.has(name)) {
    test(path, { skip: 'outside supported Script grammar or requires harness/module' });
    continue;
  }
  assert.ok(!selected.has(name));
  selected.add(name);
  test(path, () => {
    assert.match(metadata, /^flags: \[raw\]$/m);
    const negative = /^negative:/m.test(metadata);
    if (negative) assert.match(metadata, /negative:\s+phase: parse\s+type: SyntaxError/);
    const result = spawnSync('.lake/build/bin/lemma', ['run', file],
      { encoding: 'utf8', timeout: 10000, env: {} });
    assert.ifError(result.error);
    assert.equal(result.stdout, '');
    assert.equal(result.status, negative ? 1 : 0, result.stderr);
    if (negative) assert.match(result.stderr, /:\d+:\d+: syntax error: /);
    else assert.equal(result.stderr, '');
  });
}
assert.ok(selected.size > 0);
assert.deepEqual(selected, supported);
