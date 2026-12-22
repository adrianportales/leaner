// Only execute the Lean generated from the reviewed unary fixture.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { cli } from './support.mjs';
import { hash } from './project/harness.mjs';
import { imports } from './project/manifest.mjs';
import { reference } from './project/reference.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
const example = join(root, 'examples/project');
const lean = process.env.LEAN || 'lean';
const revision = '6caaee842e9495688c1567e78c0e68dbb96942aa';
const theorem = 'Generated.negate_project_correct';

function workspace(t) {
  const probe = spawnSync(lean, ['--version'], { timeout: 30_000, windowsHide: true });
  if (probe.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
    return t.skip('Install Lean 4 or set LEAN to its executable path');
  }
  assert.ifError(probe.error);
  assert.equal(probe.status, 0);
  const out = mkdtempSync(join(tmpdir(), 'leaner-proof-'));
  t.after(() => rmSync(out, { recursive: true, force: true }));
  return out;
}

function project(op, out, args = [], input = 'unary.json') {
  const run = spawnSync(cli, ['--project', op, join(example, input), '-o', out, ...args], {
    cwd: root, timeout: 420_000, windowsHide: true, encoding: 'utf8',
  });
  assert.ifError(run.error);
  assert.equal(run.status, 0, run.stderr);
  assert.equal(run.stderr, '');
  return JSON.parse(run.stdout);
}

function reject(code, from, to, message) {
  const edited = code.replace(from, to);
  assert.notEqual(edited, code);
  const run = spawnSync(lean, ['--stdin'], {
    input: edited, encoding: 'utf8', timeout: 60_000, windowsHide: true,
    env: { ...process.env, LEAN_PATH: join(root, '.lake/build/lib/lean') },
  });
  assert.ifError(run.error);
  assert.equal(run.status, 1);
  assert.match(run.stdout + run.stderr, message);
}

// Import independently compiled modules so a proof about a copied expression
// cannot substitute for the definition a downstream user actually sees.
function checkBooleanImports(t, out, code, js) {
  const dir = join(out, 'imports');
  mkdirSync(dir);
  const claims = join(root, 'tests/claims');
  const view = spawnSync(cli, ['--namespace', 'Boolean', '--numbers', 'js', join(claims, 'Boolean.ts')], {
    cwd: root, encoding: 'utf8', timeout: 60_000, windowsHide: true,
  });
  assert.ifError(view.error);
  assert.equal(view.status, 0, view.stderr);
  const { dependencies } = JSON.parse(readFileSync(join(claims, 'claim.json')));
  assert.equal(hash(view.stdout), dependencies.targetSha256);
  function build(name, source, status = 0) {
    const file = join(dir, name + '.lean');
    writeFileSync(file, source);
    const run = spawnSync(lean, ['-R', dir, '-o', join(dir, name + '.olean'), file], {
      cwd: root, encoding: 'utf8', timeout: 60_000, windowsHide: true,
      env: { ...process.env, LEAN_PATH: [dir, join(root, '.lake/build/lib/lean')].join(delimiter) },
    });
    assert.ifError(run.error);
    const log = run.stdout + run.stderr;
    assert.equal(run.status, status, log);
    if (status === 0) assert.doesNotMatch(log, /declaration uses 'sorry'|sorryAx/);
    return log;
  }
  const challenge = readFileSync(join(claims, 'ProjectBoolean.lean'), 'utf8') +
    '\nexample : ProjectBoolean.bytes = [' + [...js] + '] := by decide +kernel\n';
  build('BooleanView', view.stdout);
  const start = performance.now();
  const receipt = build('ProjectProof', code);
  const imported = performance.now();
  assert.ok(receipt.includes('Checked ' + theorem));
  assert.ok(receipt.includes('LeanerToolchain 4.19.0 ' + revision));
  const log = build('Challenge', challenge);
  const rows = log.trim().split(/\r?\n/);
  assert.deepEqual(rows.map(row => row.split(':')[0]), [theorem, 'ProjectBoolean.call', 'ProjectBoolean.twice']);
  for (const row of rows) t.diagnostic(row);
  t.diagnostic('Warm proof build ' + Math.round(imported - start) +
    ' ms, independent challenge ' + Math.round(performance.now() - imported) + ' ms');

  // A consistent proof for other valid bytes can pass its own audit. The
  // independently written statement still binds this specific stock emit.
  const different = code.replaceAll('116, 32, 102', '116, 32, 32, 102');
  assert.notEqual(different, code);
  build('ProjectProof', different);
  assert.match(build('OtherWrite', challenge, 1), /type mismatch/);
  build('ProjectProof', code);
  const identity = view.stdout.replace('(!«value»)', '«value»');
  assert.notEqual(identity, view.stdout);
  build('BooleanView', identity);
  assert.match(build('OtherView', challenge, 1), /type mismatch/);
}

test('certify a deployed unary export and independently check the exact statement and axiom boundary', t => {
  const out = workspace(t);
  if (!out) return;
  const { outputs, diagnostics } = reference({
    files: { 'unary.ts': readFileSync(join(example, 'unary.ts'), 'utf8') },
    roots: ['unary.ts'], mode: 'standard',
  });
  assert.deepEqual(diagnostics, []);
  const path = 'dist/unary.js';
  const js = Buffer.from(outputs.find(f => f.path === path).bytes, 'hex');
  assert.equal(hash(js), 'da3f598319e2f613968a874016c81a5fadb0d9a450254ca17d86fda1bf56d941');
  mkdirSync(join(out, 'dist'));
  writeFileSync(join(out, path), js);
  const { digest } = project('translate', out);
  const file = join(out, digest + '.json');
  const bytes = readFileSync(file);
  assert.equal(hash(bytes), digest);
  const { payload } = JSON.parse(bytes);
  assert.equal(payload.evidence.certification, 'notRequested');
  const start = performance.now();
  const report = project('certify', out, ['--expect', digest, '--deployed', out]);
  t.diagnostic('Certification with private rebuild ' + Math.round(performance.now() - start) +
    ' ms, checked source ' + Buffer.byteLength(report.lean.code) + ' bytes');
  assert.equal(report.schema, 'ProjectProofReport/1.0');
  assert.equal(report.manifest, digest);
  assert.equal(report.target, 'javaScript');
  assert.equal(report.operation, 'certify');
  assert.equal(report.deployment, 'matched');
  assert.equal(report.elaboration, 'passed');
  assert.equal(report.certification, 'passed');
  assert.deepEqual(report.claim, {
    theorem, export: 'negate', module: { path, sha256: hash(js) },
    predicate: 'Leaner.Source.Local.MappedUnary.Correct', anchor: 'emittedJavaScript',
    direction: 'iff', observation: 'returnAfterExportResolution', input: 'oneSourceValue',
    axioms: ['propext', 'Quot.sound'],
    assumptions: ['strictModule', 'pristineUnshadowedIntrinsicsWhenUsed'],
  });
  const { code } = report.lean;
  assert.ok(code.includes(payload.lean.code));
  assert.equal(hash(code), report.lean.digest);
  assert.equal(report.lean.toolchain, 'leanprover/lean4:v4.19.0');
  assert.equal(report.lean.revision, revision);
  assert.deepEqual(report.lean.imports, imports(code));
  assert.equal(report.lean.timeoutSeconds, '360');
  assert.deepEqual(readFileSync(file), bytes);
  assert.deepEqual(readdirSync(out).sort(), [digest + '.json', 'dist'].sort());

  checkBooleanImports(t, out, code, js);

  reject(code, '(.negated (.read "x"))', '(.lit .null)', /type mismatch/);
  reject(code, '(.read "x")', '(.read "y")', /type mismatch/);
  reject(code, '101, 120, 112', '102, 120, 112', /decide/);
  reject(code, '33, 120, 59', '33, 121, 59', /decide/); // !x; becomes !y;
  reject(code, '"unary" "x" .neg', '"other" "x" .neg', /decide/);
  reject(code, 'MappedUnary.certify (by decide +kernel) rfl', 'by sorry',
    /Unexpected project theorem axioms/);
  reject(code, /theorem negate_project_correct [\s\S]*? rfl/,
    'theorem negate_project_correct : True := by trivial', /Unexpected project theorem subject/);

  // Each edit below still gives Lean a true theorem. Merely looking for the
  // predicate, the export and the usual axioms misses these substitutions.
  const subject = /Unexpected project theorem subject/;
  const proof = 'MappedUnary.certify (by decide +kernel) rfl';
  const type = code.match(/theorem negate_project_correct :\s+([\s\S]*?) :=/)[1];
  reject(code, type + ' :=\n  ' + proof, 'False → ' + type + ' := fun _ => ' + proof, subject);
  reject(code, type + ' :=\n  ' + proof, '(' + type + ') → (' + type + ') := fun h => h', subject);
  reject(code, '116, 32, 102', '116, 32, 32, 102', subject); // Another valid layout.
  const renamed = type.replace('110, 101, 103, 97, 116, 101', '110, 101, 103, 97, 116, 111')
    .replace('"negate"', '"negato"');
  reject(code, type, renamed, subject);
  reject(code, '.neg «negate»', '.neg (fun args => negate args)', subject);
  for (const changed of [
    'id (' + proof + ')',
    'MappedUnary.certify (id (by decide +kernel)) rfl',
    'MappedUnary.certify (by decide +kernel) (id rfl)',
  ]) reject(code, proof, changed, /Unexpected project theorem proof/);
});

test('elaboration of a linked project makes no certification claim', t => {
  const out = workspace(t);
  if (!out) return;
  const { digest } = project('translate', out, [], 'project.json');
  const report = project('elaborate', out, ['--expect', digest], 'project.json');
  const { payload } = JSON.parse(readFileSync(join(out, digest + '.json')));
  assert.equal(report.manifest, digest);
  assert.equal(report.operation, 'elaborate');
  assert.equal(report.deployment, 'notRequested');
  assert.equal(report.elaboration, 'passed');
  assert.equal(report.certification, 'notRequested');
  assert.equal(report.claim, null);
  assert.ok(report.lean.code.startsWith(payload.lean.code));
  assert.deepEqual(report.lean.imports, payload.lean.imports);
  assert.equal(report.lean.digest, hash(report.lean.code));
  assert.equal(report.lean.timeoutSeconds, '360');
});
