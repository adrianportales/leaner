import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { appendFileSync, cpSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { claims } from './proofs/claims.mjs';
import { compareBuild, evaluate, replay, snapshot } from './proofs/audit.mjs';

const checkout = fileURLToPath(new URL('../', import.meta.url));
function temporary(t) {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-control-'));
  t.after(() => rmSync(dir, { recursive: true, force: true, maxRetries: 3 }));
  return dir;
}

test('requests survive a missing checker and the CLI cleans up after a blocked replay', t => {
  const dir = temporary(t);
  const result = spawnSync(process.execPath, ['test/audit-proofs.mjs', '--json'], {
    cwd: checkout, encoding: 'utf8', windowsHide: true,
    env: { ...process.env, TMPDIR: dir, TMP: dir, TEMP: dir, LEAN: join(dir, 'missing-lean') },
  });
  assert.equal(result.status, 1, result.stderr);
  const report = JSON.parse(result.stdout);
  assert.equal(report.status, 'blocked');
  assert.equal(report.kind, 'ProofReport');
  assert.equal(report.scope, 'generated-definition');
  assert.equal(new Set(report.requested).size, 63);
  assert.deepEqual(report.requested, report.roots.map(r => r.name));
  assert.ok(report.roots.every(r => r.status === 'blocked' && r.axioms === null));
  assert.equal(report.cleanup, 'passed');
  assert.deepEqual(readdirSync(dir), []);
});

test('missing, duplicate and wrong-module evidence cannot cover the requests', () => {
  const row = { ...claims[0], module: 'Numbers', matches: true, type: 'True',
    premises: [], dependencies: [], axioms: [] };
  const { roots, errors } = evaluate([row, row]);
  assert.ok(roots.every(r => r.status === 'failed'));
  assert.ok(errors.includes('Quota.grant_bounds wrong module Numbers'));
  assert.ok(errors.includes('Unexpected or duplicate theorem Quota.grant_bounds'));
  assert.ok(errors.includes('Missing requested theorem Quota.allocate_bounds'));
});

test('changed transitive definition invalidates the source lock', t => {
  const dir = temporary(t);
  snapshot(checkout, dir);
  const path = join(dir, 'Leaner/Runtime/Binary64.lean');
  const source = readFileSync(path, 'utf8');
  writeFileSync(path, source.replace('def zero', 'def otherZero'));
  assert.throws(() => snapshot(dir, temporary(t)), /Changed proof input Leaner\/Runtime\/Binary64/);
});

test('live Lean detects omissions, changed premises, a sibling, postulates and stale modules', t => {
  const probe = spawnSync(process.env.LEAN || 'lean', ['--version'], { windowsHide: true });
  if (probe.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
    return t.skip('Install Lean to run the proof mutation controls');
  }
  assert.ifError(probe.error);
  const dir = temporary(t);
  snapshot(checkout, dir);
  // Mutate only this trusted test copy, after the normal input check. All these
  // propositions still elaborate, including the definitionally equal sibling.
  const path = join(dir, 'examples/NumberProofs.lean');
  const changed = readFileSync(path, 'utf8')
    .replace('(hx : Safe x)', '(_extra : True) (hx : Safe x)')
    .replace('theorem selfEqual_iff', 'def sibling := selfEqual\ntheorem selfEqual_iff')
    .replace(': selfEqual x = true', ': sibling x = true')
    .replace('simp [selfEqual]', 'simp [sibling, selfEqual]')
    .replace('theorem sameZero_iff', 'private theorem sameZero_iff')
    .replace('ofInt 1 := by decide', 'ofInt 1 := by native_decide');
  writeFileSync(path, changed);
  const quota = join(dir, 'examples/Proofs.lean');
  writeFileSync(quota, readFileSync(quota, 'utf8')
    .replace('namespace Quota', 'namespace Quota\naxiom leak : False')
    .replace(/  unfold grant[\s\S]*?-- The stronger/, '  exact False.elim leak\n\n-- The stronger'));
  const { rows } = replay(dir);
  const { errors, roots } = evaluate(rows);
  assert.ok(errors.includes('Missing requested theorem Numbers.sameZero_iff'));
  assert.ok(errors.includes('Numbers.difference_safe changed statement'));
  assert.ok(errors.includes('Numbers.selfEqual_iff changed statement'));
  assert.ok(errors.includes('Quota.allocate_bounds unapproved axiom Quota.leak'));
  assert.ok(errors.some(e => e.startsWith('Numbers.difference_at_max_safe unapproved axiom ')));
  const good = roots.find(r => r.name === 'VSCode.toUint32_upper_half');
  assert.equal(good.status, 'passed');
  assert.equal(good.assumptions.length, 2);
  assert.ok(good.dependencies.includes('JS.Number.toInt32_upper_half'));

  const local = temporary(t);
  const library = '.lake/build/lib/lean';
  cpSync(join(dir, library), join(local, library), { recursive: true });
  assert.equal(Object.keys(compareBuild(local, dir)).length, 18);
  appendFileSync(join(local, library, 'Numbers.olean'), 'stale');
  assert.throws(() => compareBuild(local, dir), /Stale compiled module Numbers.olean/);
});
