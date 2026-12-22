// Trusted fixtures only. Preserve the artifact proof when an annotation changes.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { cli } from './support.mjs';
import { hash } from './project/harness.mjs';
import { reference } from './project/reference.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
const read = path => readFileSync(join(root, path), 'utf8');
const claim = name => read('tests/claims/' + name);
const bytes = text => '[' + [...Buffer.from(text)] + ']';
const lean = process.env.LEAN || 'lean';

function stock(name, source) {
  const file = name + '.ts';
  const result = reference({ files: { [file]: source }, roots: [file], mode: 'standard' });
  assert.deepEqual(result.diagnostics, []);
  assert.equal(result.emitSkipped, false);
  const js = result.outputs.find(o => o.path === 'dist/' + name + '.js');
  return Buffer.from(js.bytes, 'hex').toString();
}

function run(bin, args, env = process.env, expected = 0) {
  const p = spawnSync(bin, args, { cwd: root, env, timeout: 60_000, encoding: 'utf8', windowsHide: true });
  assert.ifError(p.error);
  const log = p.stdout + p.stderr;
  assert.equal(p.status, expected, log);
  if (expected === 0) assert.doesNotMatch(log, /declaration uses 'sorry'|sorryAx/);
  return log;
}

function project(dir, name, source, write) {
  const entry = name + '.ts';
  const spec = join(dir, name + '.json');
  writeFileSync(join(dir, entry), source);
  writeFileSync(spec, JSON.stringify({
    schema: 'LeanerProject/1.0', entry, roots: [entry], files: [{ path: entry, kind: 'module' }],
  }));
  const { payload } = JSON.parse(run(cli, ['--project', 'translate', spec, '--namespace', name + 'Project']));
  const path = 'dist/' + name + '.js';
  const { modules, requests, policy } = payload.loadPlan.payload;
  assert.deepEqual(modules, [{ path, sha256: hash(write) }]);
  assert.deepEqual(requests, []);
  assert.equal(policy.numbers, 'js');
  assert.equal(payload.evidence.certification, 'notRequested');
  assert.equal(payload.materials.files.find(f => f.path === entry).digest, hash(source));
  return payload.lean.code;
}

test('typed negation and isolated grant erase to the independently checked project writes', t => {
  const probe = spawnSync(lean, ['--version'], { windowsHide: true, timeout: 30_000 });
  if (probe.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') return t.skip('Lean unavailable');
  assert.ifError(probe.error);
  assert.equal(probe.status, 0);
  const dir = mkdtempSync(join(tmpdir(), 'leaner-erasure-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const env = { ...process.env, LEAN_PATH: [dir, join(root, '.lake/build/lib/lean')].join(delimiter) };
  function build(name, code, status = 0) {
    const file = join(dir, name + '.lean');
    writeFileSync(file, code);
    const start = performance.now();
    const log = run(lean, ['-R', dir, '-o', join(dir, name + '.olean'), file], env, status);
    if (status === 0 && ['Artifacts', 'Erasure', 'QuotaPolicy'].includes(name)) {
      t.diagnostic(name + ' (' + Buffer.byteLength(code) + ' bytes), ' +
        Math.round(performance.now() - start) + ' ms');
    }
    return log;
  }

  const boolean = claim('Boolean.ts');
  const grant = read('examples/Quota.ts').match(/^export function grant\([\s\S]*?^\}\n/m)[0];
  assert.equal(hash(boolean), '5350371e4381c344a166eebe98a2646bd33122a51302f8905d8fa00c99122372');
  assert.equal(hash(grant), 'ce40373ccdabb9a7e2a7cb55ffdec40ba6628a2f4a2da83b8b5c4bc78942ba3e');
  const booleanWrite = stock('Boolean', boolean);
  const grantWrite = stock('Grant', grant);
  assert.equal(booleanWrite, claim('Boolean.js') + '//# sourceMappingURL=Boolean.js.map');
  assert.equal(grantWrite, claim('Grant.js') + '//# sourceMappingURL=Grant.js.map');
  const unknown = boolean.replace('value: boolean', 'value: unknown');
  assert.notEqual(boolean, unknown);
  assert.equal(stock('Boolean', unknown), booleanWrite);

  build('BooleanProject', project(dir, 'Boolean', boolean, booleanWrite));
  const grantProject = project(dir, 'Grant', grant, grantWrite);
  build('GrantProject', grantProject);
  const quota = run(cli, ['--namespace', 'Quota', 'examples/Quota.ts']);
  assert.equal(quota, read('examples/Quota.lean'));
  build('Quota', quota);
  const artifact = [
    'import Leaner.Check.Erasure', 'import BooleanProject', 'import GrantProject',
    'def booleanBody : List UInt8 := ' + bytes(claim('Boolean.js')),
    'def booleanWrite : List UInt8 := ' + bytes(booleanWrite),
    'def grantBody : List UInt8 := ' + bytes(claim('Grant.js')),
    'def grantWrite : List UInt8 := ' + bytes(grantWrite),
    claim('Artifacts.lean'),
  ].join('\n');
  const checked = build('Artifacts', artifact);
  const typed = [
    'import Artifacts', 'import Quota',
    'def booleanSource : List UInt8 := ' + bytes(boolean),
    'def grantSource : List UInt8 := ' + bytes(grant),
    claim('Erasure.lean'),
  ].join('\n');
  const log = build('Erasure', typed);
  const quotaClaim = claim('QuotaPolicy.lean');
  const policy = build('QuotaPolicy', quotaClaim);
  for (const [output, names] of [[checked, ['booleanArtifact', 'grantArtifact']],
    [log, ['booleanErasure', 'booleanPolicy', 'grantErasure', 'grantPolicy']],
    [policy, ['allocateExact', 'allocateBounds']]]) {
    for (const name of names) {
      assert.ok(output.includes("'ErasureClaims." + name + "' depends on axioms: [propext, Quot.sound]"), output);
    }
  }
  const audit = build('Review', claim('ErasureReview.lean')).trim().split(/\r?\n/);
  assert.equal(audit.length, 8, audit.join('\n'));
  for (const line of audit) t.diagnostic(line);
  for (const [name, from, to] of [
    ['Annotation', boolean, unknown],
    ['Operand', boolean, boolean.replace('!value', '!other')],
    ['Branch', grant, grant.replace('||', '&&')],
    ['Extra', grant, grant + 'export {};\n'],
  ]) {
    assert.notEqual(from, to);
    assert.match(build(name, typed.replace(bytes(from), bytes(to)), 1), /decide/);
  }
  const wrongBody = claim('Grant.js').replace('||', '&&');
  const wrongWrite = grantWrite.replace('||', '&&');
  assert.notEqual(wrongWrite, grantWrite);
  assert.match(build('WrongBranch', artifact.replace(bytes(claim('Grant.js')), bytes(wrongBody))
    .replace(bytes(grantWrite), bytes(wrongWrite)), 1), /decide/);
  assert.match(build('WrongWrite', artifact.replace(bytes(grantWrite), bytes(grantWrite + '\n')), 1), /decide/);

  const changed = grantProject.replace('(.bigint 0)', '(.bigint 1)');
  assert.notEqual(changed, grantProject);
  build('OtherGrant', changed.replaceAll('GrantProject', 'OtherGrant'));
  assert.match(build('WrongTarget', artifact.replaceAll('GrantProject', 'OtherGrant'), 1),
    /type mismatch/);

  // Keep the real helper. A constant allocator satisfies the old bound for all
  // nonnegative budgets but fails the stronger claim and its concrete witness.
  const zero = quota.replace(/(def «allocate»[^\n]*:=)[\s\S]*?end Quota/, '$1 0\nend Quota');
  assert.notEqual(zero, quota);
  build('Quota', zero + '\nexample (a : Int) (rs : List Quota.Request) (h : 0 ≤ a) : ' +
    '0 ≤ Quota.allocate a rs ∧ Quota.allocate a rs ≤ a := ⟨Int.le_refl _, h⟩');
  build('Erasure', typed);
  const failed = build('Zero', quotaClaim, 1);
  assert.match(failed, /type mismatch|unsolved goals/);
  assert.match(failed, /decide/);
});
