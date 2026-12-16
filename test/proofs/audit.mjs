import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { claims, challenge } from './claims.mjs';
import sources from './sources.json' with { type: 'json' };

const checkout = fileURLToPath(new URL('../../', import.meta.url));
const allowedAxioms = ['propext', 'Classical.choice', 'Quot.sound'];
const boundary = {
  scope: 'generated-definition',
  anchor: 'SHA-256 of the reviewed Lean sources and matching Lake modules',
  observation: 'Only the quantified Lean property in each statement, conditional on its premises.',
  limits: 'No TypeScript, emitted JavaScript or deployment correspondence.',
  trust: ['Lean 4.19.0 kernel and library', 'Lake', 'Lean elaborator', 'proof audit scripts'],
};
const library = '.lake/build/lib/lean';
export const compiledFiles = Object.keys(sources).filter(p => p.endsWith('.lean'))
  .map(path => path.replace(/^examples\/(vscode\/)?/, '').replace(/\.lean$/, '.olean'));
const sha256 = data => createHash('sha256').update(data).digest('hex');
const configured = process.env.LEAN || 'lean';
const lean = /[\\/]/.test(configured) ? resolve(configured) : configured;
const lake = join(dirname(lean), 'lake');

function run(cwd, command, ...args) {
  const env = { ...process.env };
  for (const key of ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT']) delete env[key];
  const result = spawnSync(command, args, {
    cwd, env, encoding: 'utf8', timeout: 180_000, windowsHide: true, maxBuffer: 8 * 1024 ** 2,
  });
  if (result.error) throw result.error;
  if (result.status !== 0) {
    throw new Error(`${args.join(' ')} exited ${result.signal ?? result.status}\n${result.stdout}${result.stderr}`);
  }
  return result.stdout.trim();
}

// Copy only reviewed inputs. Never load .oleans, traces or packages from the checkout.
export function snapshot(src, dest) {
  for (const [path, expected] of Object.entries(sources)) {
    const bytes = readFileSync(join(src, path));
    if (sha256(bytes) !== expected) throw new Error('Changed proof input ' + path);
    mkdirSync(dirname(join(dest, path)), { recursive: true });
    writeFileSync(join(dest, path), bytes);
  }
}

export function replay(dir) {
  const checker = readFileSync(new URL('./Check.lean', import.meta.url));
  writeFileSync(join(dir, 'Check.lean'), checker);
  writeFileSync(join(dir, 'Expected.lean'), challenge);
  run(dir, lake, 'build');
  run(dir, lake, 'env', 'lean', '-o', library + '/Expected.olean', 'Expected.lean');
  const rows = JSON.parse(run(dir, lake, 'env', 'lean', 'Check.lean'));
  return { rows, checkerSha256: sha256(checker), challengeSha256: sha256(challenge) };
}

// Bind the replay to the Lake products used by the caller. Trust neither
// file timestamps nor Lake's adjacent .hash files to establish freshness.
export function compareBuild(src, fresh) {
  const compiled = {};
  for (const file of compiledFiles) {
    const digest = sha256(readFileSync(join(fresh, library, file)));
    if (sha256(readFileSync(join(src, library, file))) !== digest) {
      throw new Error('Stale compiled module ' + file);
    }
    compiled[file] = digest;
  }
  return compiled;
}

// Apply the reviewed policy to each report before comparing two workers.
// This checks the record for inconsistencies. The live replay checks Lean.
export function checkProofReport({ proof, inputs, tools, commands }) {
  assert.equal(proof.kind, 'ProofReport');
  assert.equal(proof.version, 1);
  for (const [key, value] of Object.entries(boundary)) assert.deepEqual(proof[key], value, key);
  for (const key of ['status', 'replay', 'freshness', 'cleanup']) {
    assert.equal(proof[key], 'passed', 'proof ' + key);
  }
  assert.deepEqual(proof.errors, []);
  assert.deepEqual(proof.sources, sources);
  assert.deepEqual(proof.toolchain, { lean: tools.lean.version, lake: tools.lake.version });
  assert.match(proof.checkerSha256, /^[a-f0-9]{64}$/);
  assert.equal(proof.checkerSha256, inputs['test/proofs/Check.lean']);
  assert.equal(proof.challengeSha256, sha256(challenge));
  assert.deepEqual(Object.keys(proof.compiled).sort(), compiledFiles.toSorted());
  for (const file of compiledFiles) assert.match(proof.compiled[file], /^[a-f0-9]{64}$/, file);
  assert.deepEqual(proof.allowedAxioms, allowedAxioms);
  assert.ok(claims.length > 0, 'empty proof requests');
  assert.deepEqual(proof.requested, claims.map(c => c.name));
  assert.deepEqual(proof.roots.map(({ name, module, statement }) =>
    ({ name, module, statement })), claims);
  for (const root of proof.roots) {
    assert.equal(root.status, 'passed', root.name);
    assert.match(root.typeSha256, /^[a-f0-9]{64}$/);
    assert.ok(Array.isArray(root.axioms) && root.axioms.every(a => allowedAxioms.includes(a)),
      root.name + ' has missing or unapproved axioms');
    assert.ok(Array.isArray(root.dependencies) && root.dependencies.length > 0 &&
      root.dependencies.every(d => typeof d === 'string' && d.length > 0), root.name);
    assert.ok(Array.isArray(root.assumptions) && root.assumptions.every(a =>
      a.disposition === 'external' && typeof a.statement === 'string' && a.statement.length > 0));
    // Every arrow in the fixed M0 statements introduces a top-level premise.
    // This inventory check is specific to those requests, not a Lean parser.
    assert.equal(root.assumptions.length, root.statement.split('→').length - 1, root.name);
  }
  const audits = commands.filter(c => c.lane === 'proofs');
  assert.equal(audits.length, 1, 'expected one proof audit');
  assert.equal(audits[0].stdoutSha256, sha256(JSON.stringify(proof) + '\n'), 'audit output digest');
}

function pendingRoots() {
  return claims.map(claim => ({
    ...claim, status: 'blocked', axioms: null, dependencies: null, assumptions: null,
  }));
}

export function evaluate(rows) {
  const roots = pendingRoots();
  const errors = [];
  const byName = new Map(roots.map(root => [root.name, root]));
  if (!roots.length || byName.size !== roots.length) throw new Error('Empty or duplicate requests');
  for (const row of rows) {
    const root = byName.get(row.name);
    if (!root) {
      errors.push('Unexpected or duplicate theorem ' + row.name);
      continue;
    }
    byName.delete(row.name);
    const faults = [];
    if (row.module !== root.module) faults.push('wrong module ' + row.module);
    if (row.matches !== true) faults.push('changed statement');
    for (const axiom of row.axioms) {
      if (!allowedAxioms.includes(axiom)) faults.push('unapproved axiom ' + axiom);
    }
    Object.assign(root, {
      status: faults.length ? 'failed' : 'passed',
      typeSha256: sha256(row.type),
      axioms: row.axioms.sort(),
      dependencies: row.dependencies.sort(),
      assumptions: row.premises.map(statement => ({ statement, disposition: 'external' })),
    });
    for (const fault of faults) errors.push(root.name + ' ' + fault);
  }
  for (const root of byName.values()) {
    root.status = 'failed';
    errors.push('Missing requested theorem ' + root.name);
  }
  return { roots, errors };
}

export function auditProofs() {
  const report = {
    kind: 'ProofReport', version: 1, status: 'blocked', ...boundary,
    toolchain: {}, allowedAxioms, requested: claims.map(c => c.name),
    roots: pendingRoots(), errors: [], replay: 'blocked', freshness: 'blocked', cleanup: 'skipped',
  };
  let dir;
  try {
    dir = mkdtempSync(join(tmpdir(), 'leaner-proofs-'));
    snapshot(checkout, dir);
    report.sources = sources;
    report.toolchain.lean = run(dir, lean, '--version');
    report.toolchain.lake = run(dir, lake, '--version');
    const actual = run(dir, lake, 'env', 'lean', '--version');
    if (actual !== report.toolchain.lean || !actual.includes('version 4.19.0,') ||
        !actual.includes('commit 6caaee842e94') || !report.toolchain.lake.includes('5.0.0-6caaee8')) {
      throw new Error('Toolchain does not match the Lean 4.19.0 release');
    }
    report.replay = 'failed';
    const { rows, checkerSha256, challengeSha256 } = replay(dir);
    Object.assign(report, evaluate(rows), { checkerSha256, challengeSha256 });
    if (!report.errors.length) report.replay = 'passed';
    report.freshness = 'failed';
    report.compiled = compareBuild(checkout, dir);
    report.freshness = 'passed';
    report.status = report.replay;
  } catch (error) {
    report.status = error.code === 'ENOENT' && error.syscall?.startsWith('spawnSync') ? 'blocked' : 'failed';
    for (const root of report.roots) {
      if (root.status === 'passed') root.status = 'blocked';
    }
    report.errors.push(error.message);
  } finally {
    if (dir) {
      try {
        rmSync(dir, { recursive: true, force: true, maxRetries: 3 });
        report.cleanup = 'passed';
      } catch (error) {
        report.cleanup = report.status = 'failed';
        report.errors.push(error.message);
      }
    }
  }
  return report;
}
