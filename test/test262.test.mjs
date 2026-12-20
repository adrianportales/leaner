import assert from 'node:assert/strict';
import test from 'node:test';
import { translate, verify } from './support.mjs';
import { check, expressions, functions, leanChecks, nodeResults } from './test262/division.mjs';

test('Test262 division expressions on Node.js', async t => {
  check(await nodeResults());
  t.diagnostic(`23 checks, 32 expressions, Node ${process.version}`);
});

for (const path of ['primitive', 'machine', 'generated']) {
  test('Test262 division expressions on Lean ' + path, t => {
    const code = path === 'generated' ? translate(functions(true)) : '';
    const log = verify(t, leanChecks(path, code));
    if (log === null) return;
    const rows = log.trim().split(/\r?\n/).map(line => {
      const parts = line.match(/^result (\w+) (\d+)$/);
      assert.ok(parts, 'unexpected Lean output: ' + line);
      return [parts[1], BigInt(parts[2]).toString(16).padStart(16, '0')];
    });
    check(rows);
    t.diagnostic('23 checks, 32 expressions, evaluator and kernel');
  });
}

test('the observer rejects lost signs, incomplete output and reassociated division', async () => {
  const rows = await nodeResults();
  const flipped = rows.map(([id, bits]) => [id, id === 'T8_1' ? '0000000000000000' : bits]);
  assert.throws(() => check(flipped), /T8_1: wrong zero sign/);
  assert.throws(() => check(rows.slice(1)), /missing or extra/);
  const rhs = rows.find(([id]) => id === 'T9_5_rhs')[1];
  const regrouped = rows.map(([id, bits]) => [id, id === 'T9_5' ? rhs : bits]);
  assert.throws(() => check(regrouped), /T9_5: grouping/);
  const duplicated = rows.with(1, rows[0]);
  assert.throws(() => check(duplicated), /identity/);
  assert.equal(expressions.filter(([id]) => id.endsWith('_reciprocal')).length, 8);
});
