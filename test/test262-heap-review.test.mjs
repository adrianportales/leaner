import assert from 'node:assert/strict';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { sha256 } from './baseline/observe.mjs';
import { limits } from './test262/heap/replay.mjs';
import { review, reviewFile } from './test262/heap/review.mjs';
import { scriptMain } from './test262/heap/script.mjs';
import { modes, prepareVariant, controlInputs } from './test262/heap/script-inputs.mjs';

const files = new Map(['harness/assert.js', 'harness/sta.js', 'runtime.js', 'bad.js']
  .map(path => [path, Buffer.from('// ' + path)]));
const bytes = data => Buffer.from(JSON.stringify(data, null, 2) + '\n');
const diagnostic = { code: 'JS_SYNTAX', message: 'duplicate binding', line: 1, column: 4, fileName: 'stdin.js' };
const counts = passed => ({ passed, failed: 0, unsupported: 0, exhausted: 0, skipped: 0, blocked: 0 });

function example({ isolated = false, clock = false } = {}) {
  const rows = ['runtime.js', 'bad.js'].map((path, i) => ({
    path, sha256: sha256(files.get(path)), includes: [], flags: i ? ['module'] : [],
    ...(i ? { negative: { phase: 'parse', type: 'SyntaxError' } } : {}),
  }));
  const header = {
    kind: 'Test262GoalReplay', version: 1, archiveSha256: sha256('fixture'), selected: 2, variants: 3,
    ...(clock ? { host: { clock: [0] } } : {}),
  };
  const plan = { ...header, rows };
  const report = {
    ...header, batchSize: isolated ? 1 : 6, limits, controls: [], results: [],
    completeFiles: 2, counts: counts(3), syntax: counts(1), runtime: counts(2),
  };
  function executed(key, index = 0) {
    return { batchSha256: sha256(key + (isolated ? index : '')), index: isolated ? 0 : index,
      ...(isolated ? {} : { sharedFunctions: index, ...(index ? { checkedEquality: true } : {}) }) };
  }
  for (const row of rows.toReversed()) {
    const phase = row.negative ? 'syntax' : 'runtime';
    for (const variant of modes(row)) {
      const inputs = controlInputs(files, phase, variant, clock);
      inputs.forEach(({ input, name, expected }, i) => report.controls.push({
        phase, variant, name, inputSha256: sha256(input), status: 'passed',
        ...(expected ? { expected, ...executed('control' + variant, i) } : {}),
        ...(name === 'early error' ? { diagnostic } : { generatedSha256: sha256(name) }),
      }));
      const input = prepareVariant(files, row, variant).input;
      report.results.push({ ...row, variant, status: 'passed', inputSha256: sha256(input),
        ...(row.negative ? { diagnostic } : { generatedSha256: sha256(variant), ...executed(variant) }) });
    }
  }
  const check = (data = bytes(report)) => review(files, plan, isolated, data);
  return { check, report, plan };
}

test('review binds the requested archive inputs while comparing programs across clock and batch settings', () => {
  const plain = example();
  const a = plain.check();
  assert.equal(a.allPassed, true);
  assert.deepEqual(a.outstanding, []);
  assert.equal(a.reportSha256, sha256(bytes(plain.report)));
  for (const setup of [{ clock: true }, { isolated: true }, { isolated: true, clock: true }]) {
    const b = example(setup).check();
    assert.notEqual(a.reportSha256, b.reportSha256);
    assert.equal(a.casesSha256, b.casesSha256);
  }
  assert.throws(() => plain.check(bytes(example({ clock: true }).report)));
  assert.throws(() => plain.check(bytes(example({ isolated: true }).report)));
});

test('review preserves blocked observations and counts incomplete files once', () => {
  const { report, check } = example();
  const before = check();
  for (const row of report.results.slice(1)) {
    row.status = 'blocked';
    row.reason = 'missing clock sample';
    report.runtime.passed--;
    report.runtime.blocked++;
    report.counts.passed--;
    report.counts.blocked++;
  }
  report.completeFiles--;
  const after = check();
  assert.equal(after.allPassed, false);
  assert.equal(after.completeFiles, 1);
  assert.equal(after.counts.blocked, 2);
  assert.deepEqual(after.outstanding, ['strict', 'sloppy'].map(variant => ({
    path: 'runtime.js', variant, status: 'blocked', reason: 'missing clock sample',
  })));
  assert.equal(after.casesSha256, before.casesSha256);
  report.completeFiles--;
  assert.throws(() => check());
});

test('review rejects changed identities, control results, phase evidence and variant totals', () => {
  const { check, report } = example();
  for (const mutate of [
    r => r.archiveSha256 = sha256('other'),
    r => r.limits.fuel++,
    r => r.controls.pop(),
    r => r.controls[0].status = 'failed',
    r => r.controls[2].inputSha256 = sha256('other'),
    r => delete r.controls[3].checkedEquality,
    r => r.controls[3].expected = 'completed',
    r => r.controls[3].batchSha256 = sha256('other'),
    r => r.results[0].diagnostic.code = 'OTHER',
    r => r.results[0].diagnostic.column = 0,
    r => r.results[0].generatedSha256 = sha256('unexpected'),
    r => r.results[1].inputSha256 = sha256('changed'),
    r => r.results[1].sha256 = sha256('changed'),
    r => r.results[1].index = 2,
    r => r.results[1].sharedFunctions = 12,
    r => r.results[1].reason = 'missing clock sample',
    r => { r.results[1].status = ['passed']; r.results[1].reason = 'changed'; r.completeFiles--; },
    r => { r.results[2].status = 'other'; r.results[2].reason = 'changed'; },
    r => delete r.results[1].generatedSha256,
    r => r.results[1] = r.results[2],
    r => r.results.pop(),
    r => r.results[2].variant = 'other',
    r => r.runtime.passed++,
    r => r.counts.passed--,
    r => r.completeFiles--,
    r => r.variants--,
  ]) {
    const changed = structuredClone(report);
    mutate(changed);
    assert.throws(() => check(bytes(changed)), { name: 'AssertionError' }, String(mutate));
  }
  const changed = structuredClone(report);
  changed.results[1].generatedSha256 = sha256('another program');
  assert.notEqual(check(bytes(changed)).casesSha256, check().casesSha256);
  assert.throws(() => check(Buffer.from(bytes(report).toString().replace('{', '{"kind":"duplicate",'))));
});

test('review requires an explicit report and checks the archive before opening it', t => {
  const log = t.mock.method(console, 'log', () => {});
  const err = t.mock.method(console, 'error', () => {});
  assert.equal(scriptMain(['--review']), 2);
  assert.equal(scriptMain(['--review', '--epoch-clock']), 2);
  assert.equal(scriptMain(['--review', 'saved', '--review', 'second']), 2);
  assert.equal(scriptMain(['--plan', '--review', 'saved']), 2);
  assert.equal(err.mock.callCount(), 4);
  assert.equal(scriptMain(['--review', 'saved', '--epoch-clock', '']), 1);
  const result = JSON.parse(log.mock.calls[0].arguments[0]);
  assert.equal(result.kind, 'Test262GoalReview');
  assert.equal(result.status, 'blocked');
  assert.deepEqual(result.host, { clock: [0] });
  assert.equal(result.executed, 0);
});

test('non-passing outcomes remain distinct even with internally consistent counts', () => {
  for (const status of ['failed', 'unsupported', 'exhausted', 'skipped', 'blocked']) {
    const { report, check } = example();
    const row = report.results[1];
    row.status = status;
    row.reason = 'fixture';
    if (['unsupported', 'skipped'].includes(status)) {
      for (const key of ['index', 'generatedSha256', 'batchSha256', 'sharedFunctions']) delete row[key];
    }
    for (const count of [report.runtime, report.counts]) {
      count.passed--;
      count[status]++;
    }
    report.completeFiles--;
    const observation = check();
    assert.equal(observation.allPassed, false);
    assert.equal(observation.counts[status], 1);
  }
});

test('file review preserves nonzero exit codes for outstanding cases and invalid evidence', t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-review-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const path = join(dir, 'report.json');
  const { plan, report } = example();
  const log = t.mock.method(console, 'log', () => {});
  const read = code => {
    assert.equal(reviewFile(files, plan, false, path), code);
    return JSON.parse(log.mock.calls.at(-1).arguments[0]);
  };
  assert.equal(read(1).status, 'blocked');
  writeFileSync(path, bytes(report));
  assert.equal(read(0).allPassed, true);
  report.results[1].status = 'exhausted';
  report.results[1].reason = 'heap step limit';
  writeFileSync(path, bytes(report));
  assert.equal(read(1).status, 'failed');
  for (const count of [report.runtime, report.counts]) {
    count.passed--;
    count.exhausted++;
  }
  report.completeFiles--;
  writeFileSync(path, bytes(report));
  assert.equal(read(1).counts.exhausted, 1);
});
