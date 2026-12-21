// Use the Test262 parse goal for each selected file. Never run these
// programs in Node. The CLI parses the bytes and Lean evaluates the heap.
import { archiveSha256, readArchive } from './archive.mjs';
import { executeBatch, parseTest, positiveSyntaxControl } from './batch.mjs';
import { controls, limits } from './replay.mjs';
import {
  assemble, cases, dependencies, metadata, repository, revision, selectionSha256, startup,
} from './selection.mjs';
import { sample } from './survey.mjs';

const directive = Buffer.from('"use strict";\n');
const counts = () => ({ passed: 0, failed: 0, unsupported: 0, blocked: 0, exhausted: 0, skipped: 0 });

export function modes(row) {
  if (row.flags.includes('module')) return ['module'];
  if (row.flags.includes('onlyStrict')) return ['strict'];
  return ['strict', 'sloppy'];
}

function prefix(source, variant) {
  return variant === 'strict' ? Buffer.concat([directive, source]) : source;
}

function runtimeInput(files, body, variant, includes = []) {
  const script = variant !== 'module';
  const parts = [...startup, ...includes.map(name => 'harness/' + name)].map(path => files.get(path));
  const input = prefix(assemble([...parts, body], script), variant);
  return { input, script };
}

export function prepareVariant(files, row, variant) {
  const raw = files.get(row.path);
  if (row.negative) return { input: prefix(raw, variant), script: variant !== 'module' };
  return runtimeInput(files, raw, variant, row.includes);
}

function original(files) {
  const rows = cases.map(({ path, sha256, mode, includes }) => {
    const fields = metadata(files.get(path), mode, includes);
    if (!fields) throw new Error('unreviewed metadata in ' + path);
    return {
      path, sha256, group: 'original', flags: mode === 'script' ? [] : [mode],
      includes: includes.map(name => name.slice('harness/'.length)), metadata: fields,
    };
  });
  return { rows, dependencies, selectionSha256 };
}

// Test both directions of a goal-sensitive distinction before crediting
// any negative case. Await can name a binding in strict Script code.
function syntaxChecks(variant) {
  const script = variant !== 'module';
  const good = { sloppy: 'with ({}) {}', strict: 'var await;', module: 'export const x = 1;' };
  const bad = { sloppy: 'let x; let x;', strict: 'with ({}) {}', module: 'var await;' };
  return [
    { name: 'valid syntax', ...positiveSyntaxControl(prefix(Buffer.from(good[variant]), variant), script) },
    { name: 'early error', ...parseTest(prefix(Buffer.from(bad[variant]), variant), script) },
  ];
}

function runtimeChecks(files, variant, isolated, epochClock) {
  const clock = epochClock ? 'assert.sameValue(Date.now(), 0);\n' : '';
  const scope = variant === 'module' ? 'assert.sameValue(this, undefined);' : `
    function checkReceiver() { return this; }
    assert.sameValue(this, globalThis);
    assert.sameValue(globalThis.checkReceiver, checkReceiver);
    assert.sameValue(checkReceiver(), ${variant === 'strict' ? 'undefined' : 'globalThis'});
  `;
  const inputs = controls.map(([, body, expected]) => ({
    ...runtimeInput(files, Buffer.from(clock + scope + '\n' + body), variant), expected,
  }));
  const out = isolated ? inputs.flatMap(item => executeBatch([item], { epochClock })) :
    executeBatch(inputs, { share: true, check: true, epochClock });
  return out.map((result, i) => ({ name: controls[i][0], expected: controls[i][2], ...result }));
}

function run(files, plan, isolated) {
  const { rows, ...meta } = plan;
  const batchSize = isolated ? 1 : 6;
  const epochClock = plan.host?.clock !== undefined;
  const report = {
    ...meta, batchSize, limits, controls: [], counts: counts(),
    syntax: counts(), runtime: counts(), results: [],
  };
  const incomplete = new Set();
  function record(row, variant, result) {
    report.results.push({ ...row, variant, ...result });
    report.counts[result.status]++;
    report[row.negative ? 'syntax' : 'runtime'][result.status]++;
    if (result.status !== 'passed') incomplete.add(row.path);
    if (process.stderr.isTTY) console.error(result.status, variant, row.path, result.reason || '');
  }

  for (const phase of ['syntax', 'runtime']) {
    for (const variant of ['module', 'strict', 'sloppy']) {
      const subset = rows.filter(row => (phase === 'syntax') === Boolean(row.negative) &&
        modes(row).includes(variant));
      if (!subset.length) continue;
      const checks = phase === 'syntax' ? syntaxChecks(variant) :
        runtimeChecks(files, variant, isolated, epochClock);
      report.controls.push(...checks.map(check => ({ phase, variant, ...check })));
      if (checks.some(c => c.status !== 'passed')) {
        for (const row of subset) record(row, variant, { status: 'blocked', reason: 'failed replay control' });
      } else if (phase === 'syntax') {
        for (const row of subset) {
          const { input, script } = prepareVariant(files, row, variant);
          record(row, variant, parseTest(input, script));
        }
      } else {
        // Group by exact ordered helper list within one mode. This only
        // affects scheduling. Each test has a dedicated initial state.
        for (const group of Map.groupBy(subset, row => row.includes.join(',')).values()) {
          for (let i = 0; i < group.length; i += batchSize) {
            const chunk = group.slice(i, i + batchSize);
            const out = executeBatch(chunk.map(row => prepareVariant(files, row, variant)),
              { share: !isolated, epochClock });
            chunk.forEach((row, j) => record(row, variant, out[j]));
          }
        }
      }
    }
  }
  report.completeFiles = rows.length - incomplete.size;
  return report;
}

const identity = {
  kind: 'Test262GoalReplay', version: 1, repository, revision, archiveSha256,
};

function usage() {
  console.error('Usage: node test/test262/heap/broad.mjs --script [--epoch-clock] [--isolated] [--plan] [ARCHIVE [SCOPE ...]]');
  return 2;
}

export function scriptMain(args) {
  const options = new Set();
  while (args[0]?.startsWith('-')) {
    const option = args.shift();
    if (!['--plan', '--isolated', '--epoch-clock'].includes(option) || options.has(option)) return usage();
    options.add(option);
  }
  const [archive = 'target/test262.tar.gz', ...scopes] = args;
  if (!scopes.length) scopes.push('all');
  const old = scopes.some(s => s === 'original' || cases.some(row => row.path === s));
  const clock = options.has('--epoch-clock');
  if (old && clock) return usage();
  const provenance = clock ? { ...identity, host: { clock: [0] } } : identity;
  let files, pool;
  try {
    files = readArchive(archive);
    pool = old ? original(files) : sample(files);
  } catch (error) {
    console.log(JSON.stringify({ ...provenance, status: 'blocked', reason: error.message, executed: 0 }));
    return 1;
  }
  const known = new Set();
  const rows = pool.rows.filter(row => {
    const keys = ['all', row.group, row.path, row.negative ? 'syntax' : 'runtime'];
    for (const key of keys) known.add(key);
    return keys.some(key => scopes.includes(key));
  });
  if (!rows.length || scopes.some(scope => !known.has(scope))) return usage();
  const variants = rows.reduce((n, row) => n + modes(row).length, 0);
  const plan = { ...provenance, ...pool, selected: rows.length, variants, rows };
  if (options.has('--plan')) {
    console.log(JSON.stringify(plan, null, 2));
    return 0;
  }
  const report = run(files, plan, options.has('--isolated'));
  console.log(JSON.stringify(report, null, 2));
  return report.counts.passed === variants ? 0 : 1;
}
