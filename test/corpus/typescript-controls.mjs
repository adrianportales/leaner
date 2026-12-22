// Compare two compiler profiles without executing a corpus program or
// treating the reconstruction as an upstream harness run.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { accessSync, constants, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { review } from './typescript-baselines.mjs';

const local = file => fileURLToPath(new URL(file, import.meta.url));
const worker = local('typescript-worker.mjs');
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const budget = { timeoutMs: 60_000, maxBuffer: 256 * 1024, heapMiB: 256 };

export function runCompiler(stage, units) {
  const input = JSON.stringify(units);
  assert.ok(Buffer.byteLength(input) <= 8192);
  const reads = [
    process.execPath, worker,
    ...['typescript-baselines.mjs', 'verify-cache.mjs', 'inventory.mjs', 'sources.json'].map(local),
    ...['package.json', 'lib/typescript.js', 'lib/lib.es5.d.ts', 'lib/lib.decorators.d.ts',
      'lib/lib.decorators.legacy.d.ts'].map(path => local('../../node_modules/typescript/' + path)),
  ];
  if (stage === 'project') {
    reads.push(local('../project/harness.mjs'), ...['decode', 'emit', 'facts', 'host', 'outputs', 'protocol',
      'worker'].map(name => local('../../src/project/' + name + '.mjs')));
  }
  // Missing compiler files block this stage. A digest mismatch inside
  // the worker, by contrast, fails the comparison.
  for (const path of reads) accessSync(path, constants.R_OK);
  const cwd = mkdtempSync(join(tmpdir(), 'leaner-ts-control-'));
  try {
    const child = spawnSync(process.execPath, [
      '--permission', '--no-addons', '--max-old-space-size=' + budget.heapMiB,
      ...reads.map(path => '--allow-fs-read=' + path), worker, stage,
    ], {
      input, cwd, env: {}, encoding: 'utf8', windowsHide: true, maxBuffer: budget.maxBuffer,
      timeout: budget.timeoutMs, killSignal: 'SIGKILL',
    });
    // Worker stderr can include source text. Never forward it into reports.
    if (child.error) throw child.error;
    if (child.status !== 0 || child.stderr) throw new Error('compiler worker failed');
    const result = JSON.parse(child.stdout);
    assert.equal(child.stdout, JSON.stringify(result) + '\n');
    assert.equal(result.stage, stage);
    assert.equal(result.synthetic, units === null);
    return result;
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}

export function validateReference(seed, row) {
  assert.deepEqual(row.unit, seed.unit);
  const preserve = seed.unit.path === 'preserveConstEnums.ts';
  assert.equal(row.mode, preserve ? 'preserve' : 'standard');
  assert.deepEqual(row.options, {
    target: 1, noResolve: false, newLine: 0, noErrorTruncation: true, skipDefaultLibCheck: true,
    types: [], lib: ['lib.es5.d.ts'], ...(preserve ? { preserveConstEnums: true } : {}),
  });
  assert.equal(row.emitSkipped, false);
  if (seed.javascript) {
    assert.deepEqual(row.diagnostics, []);
    const { path, bytes, sha256 } = seed.javascript;
    assert.deepEqual(row.writes, [{ path, bytes, sha256 }]);
  } else {
    assert.deepEqual(row.errors, seed.diagnostics);
    assert.equal(row.diagnostics.length, seed.diagnostics.spans.length);
    for (const [i, item] of row.diagnostics.entries()) {
      const { row: line, col: column, code, start, length } = seed.diagnostics.spans[i];
      const { messageSha256, ...metadata } = item;
      assert.match(messageSha256, /^[0-9a-f]{64}$/);
      assert.deepEqual(metadata, { phase: 'semantic', category: 'Error', file: seed.unit.path,
        line, column, code, start, length });
    }
  }
}

export function compareProject(stock, project) {
  assert.equal(stock.stage, 'stock');
  assert.equal(project.stage, 'project');
  assert.equal(stock.synthetic, project.synthetic);
  assert.deepEqual(stock.tools, project.tools);
  assert.equal(stock.rows.length, 5);
  assert.equal(project.rows.length, 5);
  for (const [i, row] of project.rows.entries()) {
    const { mode, unit, options, diagnostics, writes, emitSkipped } = row;
    assert.deepEqual({ mode, unit, options, diagnostics, writes, emitSkipped }, stock.rows[i]);
    assert.equal(options.strict, true);
    assert.equal(options.target, 9); // ES2022
    assert.equal(options.module, 99); // ESNext
    assert.equal(options.moduleResolution, 100); // Bundler
    assert.equal(emitSkipped, mode === 'deny');
    const stem = 'dist/' + unit.path.slice(0, -3);
    assert.deepEqual(writes.map(w => w.path), emitSkipped ? [] :
      ['.js.map', '.js', '.d.ts.map', '.d.ts'].map(suffix => stem + suffix));
    for (const write of writes) {
      assert.ok(Number.isSafeInteger(write.bytes) && write.bytes > 0);
      assert.match(write.sha256, /^[0-9a-f]{64}$/);
    }
    assert.match(row.request, /^[0-9a-f]{64}$/);
    assert.match(row.snapshot, /^[0-9a-f]{64}$/);
    assert.match(row.producer, /^[0-9a-f]{64}$/);
    const blockers = diagnostics.length ? ['diagnostics'] : [];
    if (emitSkipped) blockers.push('skipped', 'incomplete', 'no-executable');
    assert.deepEqual(row.blockers, blockers);
  }
  const [preserve, erased, errors, denied, merged] = project.rows;
  assert.deepEqual(project.rows.map(r => r.mode), ['preserve', 'standard', 'standard', 'deny', 'standard']);
  assert.deepEqual(preserve.options, { ...erased.options, preserveConstEnums: true });
  assert.deepEqual(denied.options, { ...errors.options, noEmitOnError: true });
  assert.deepEqual(merged.diagnostics.map(d => d.code), [2366]);
  assert.deepEqual(stock.nullCheckControl, {
    ...stock.rows[4], options: { ...merged.options, strictNullChecks: false }, diagnostics: [],
  });
  assert.equal(new Set(project.rows.map(row => row.request)).size, 5);
  assert.equal(preserve.snapshot, erased.snapshot);
  assert.equal(errors.snapshot, denied.snapshot);
  const javascript = row => row.writes.find(w => w.path.endsWith('.js')).sha256;
  assert.notEqual(javascript(preserve), javascript(erased));
  assert.deepEqual(preserve.diagnostics, []);
  assert.deepEqual(erased.diagnostics, []);
  assert.ok(errors.diagnostics.length > 0);
  assert.deepEqual(denied.diagnostics, [
    ...errors.diagnostics, ...errors.diagnostics.map(d => ({ ...d, phase: 'emit' })),
  ]);
  return project.rows;
}

export function compare(root) {
  const units = {};
  const { status, selectionSha256, execution, seeds } = review(root, units);
  const report = {
    kind: 'TypeScriptCompilerControls', version: 1, status, selectionSha256, execution,
    scope: 'compileOnly', budget, driverSha256: hash(readFileSync(new URL(import.meta.url))),
    workerSha256: hash(readFileSync(worker)), harnessSha256: hash(readFileSync(local('../project/harness.mjs'))),
    references: [], projects: [],
  };
  if (status !== 'verified') return report;
  let phase = 'reference';
  try {
    const references = runCompiler(phase, units);
    report.tools = references.tools;
    report.references = references.rows;
    assert.equal(references.synthetic, false);
    assert.equal(references.rows.length, seeds.length);
    for (const [i, seed] of seeds.entries()) validateReference(seed, references.rows[i]);
    // A failed upstream layout comparison must never start the W06 comparison.
    phase = 'stock';
    const stock = runCompiler(phase, units);
    assert.deepEqual(stock.tools, references.tools);
    report.nullCheckControl = stock.nullCheckControl;
    phase = 'project';
    const project = runCompiler(phase, units);
    report.projects = compareProject(stock, project);
    assert.deepEqual(report.projects.map(row => row.unit),
      [0, 0, 1, 1, 2].map(index => seeds[index].unit));
    assert.deepEqual(report.projects[2].diagnostics, references.rows[1].diagnostics);
    return { ...report, status: 'matched' };
  } catch (error) {
    if (['ENOENT', 'EPERM', 'EACCES'].includes(error.code)) {
      return { ...report, status: 'blocked', phase, reason: 'workerUnavailable' };
    }
    if (['ENOBUFS', 'ETIMEDOUT'].includes(error.code)) {
      return { ...report, status: 'failed', phase, reason: 'workerLimit' };
    }
    return { ...report, status: 'failed', phase,
      reason: error.message === 'compiler worker failed' ? 'worker' : 'comparison' };
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length > 3 || process.argv[2] === '') {
    console.error('Usage: node test/corpus/typescript-controls.mjs [cache-directory]');
    process.exitCode = 2;
  } else {
    const report = compare(resolve(process.argv[2] ?? 'target/corpus-cache'));
    console.log(JSON.stringify(report, null, 2));
    if (report.status !== 'matched') process.exitCode = 1;
  }
}
