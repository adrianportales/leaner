// Optional offline Test262 survey. The selection is frozen before either
// tool is invoked. Node handles bytes, process supervision and reporting.
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { readArchive, archiveSha256 } from './archive.mjs';
import { executeBatch, parseTest, positiveSyntaxControl } from './batch.mjs';
import { controls, limits } from './replay.mjs';
import { assemble, repository, revision, startup } from './selection.mjs';
import { sample, selectionDigest } from './survey.mjs';
import { scriptMain } from './script.mjs';

const batchSize = 4;
const strict = Buffer.from('"use strict";\n');
const counts = () => ({ passed: 0, failed: 0, unsupported: 0, blocked: 0, exhausted: 0, skipped: 0 });

export function prepare(files, row) {
  const raw = files.get(row.path);
  const source = row.negative ? raw : assemble([
    ...startup.map(h => files.get(h)),
    ...row.includes.map(h => files.get('harness/' + h)), raw,
  ]);
  return row.flags.includes('module') ? source : Buffer.concat([strict, source]);
}

export function variants(row, outcome) {
  const module = row.flags.includes('module');
  const variant = module ? 'module' : 'strict-script-as-module';
  const results = [{ ...row, variant, ...outcome }];
  if (!module && !row.flags.includes('onlyStrict')) {
    results.push({ ...row, variant: 'sloppy', status: 'skipped', reason: 'strict modules only' });
  }
  return results;
}

function checkControls(files, runtime, syntax) {
  const checks = [];
  if (syntax) {
    if (!runtime) checks.push({ name: 'valid shadowing', ...positiveSyntaxControl() });
    checks.push({ name: 'early error', ...parseTest(Buffer.from('let x; let x;')) });
  }
  if (runtime) {
    const prelude = startup.map(path => files.get(path));
    const inputs = controls.map(([, body, expected]) => ({
      input: assemble([...prelude, Buffer.from(body)]), expected,
    }));
    const results = executeBatch(inputs);
    results.forEach((row, i) => checks.push({ name: controls[i][0], expected: controls[i][2], ...row }));
  }
  return checks;
}

const identity = {
  kind: 'Test262HeapSurvey', version: 1, repository, revision, archiveSha256,
  selectionSha256: selectionDigest,
};

function replay(files, plan, rows) {
  const { inventory, groups, dependencies } = plan;
  const syntax = rows.filter(row => row.negative);
  const runtime = rows.filter(row => !row.negative);
  const checks = checkControls(files, runtime.length, syntax.length);
  const ready = checks.every(c => c.status === 'passed');
  const report = {
    ...identity, inventory, groups, dependencies, batchSize, limits,
    selected: rows.length, controls: checks, counts: counts(),
    runtime: counts(), syntax: counts(), results: [],
  };
  const record = (row, outcome) => {
    for (const result of variants(row, outcome)) {
      report.counts[result.status]++;
      report[row.negative ? 'syntax' : 'runtime'][result.status]++;
      report.results.push(result);
    }
    if (process.stderr.isTTY) console.error(outcome.status, row.path, outcome.reason || '');
  };
  if (!ready) {
    for (const row of rows) record(row, { status: 'blocked', reason: 'failed replay control' });
  } else {
    for (const row of syntax) record(row, parseTest(prepare(files, row)));
    for (let i = 0; i < runtime.length; i += batchSize) {
      const chunk = runtime.slice(i, i + batchSize);
      const results = executeBatch(chunk.map(row => ({ input: prepare(files, row) })));
      chunk.forEach((row, j) => record(row, results[j]));
    }
  }
  return report;
}

function main(args) {
  if (args[0] === '--script') return scriptMain(args.slice(1));
  const list = args[0] === '--plan';
  if (list) args.shift();
  const [archive = 'target/test262.tar.gz', scope = 'all'] = args;
  if (args.length > (list ? 1 : 2) || archive.startsWith('-')) {
    console.error('Usage: node test/test262/heap/broad.mjs [--plan] [ARCHIVE [GROUP_OR_TEST]]');
    return 2;
  }
  let files, plan;
  try {
    files = readArchive(archive);
    plan = sample(files);
  } catch (error) {
    console.log(JSON.stringify({ ...identity, status: 'blocked', reason: error.message, executed: 0 }));
    return 1;
  }
  if (list) {
    console.log(JSON.stringify({ ...identity, ...plan }, null, 2));
    return 0;
  }
  const selected = plan.rows.filter(row => scope === 'all' || scope === row.path ||
    scope === row.group || scope === (row.negative ? 'syntax' : 'runtime'));
  if (!selected.length) {
    console.error('No such group or test in the pinned sample.');
    return 2;
  }
  const report = replay(files, plan, selected);
  console.log(JSON.stringify(report, null, 2));
  return report.counts.passed === selected.length ? 0 : 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  process.exitCode = main(process.argv.slice(2));
}
