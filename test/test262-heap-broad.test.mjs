import assert from 'node:assert/strict';
import { mkdtempSync, rmSync, truncateSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { readArchive } from './test262/heap/archive.mjs';
import { parseResult, readings } from './test262/heap/batch.mjs';
import { prepare, variants } from './test262/heap/broad.mjs';
import { fields } from './test262/heap/survey.mjs';

test('broad replay refuses a changed archive before decompression', t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-test262-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const path = join(dir, 'changed.tar.gz');
  writeFileSync(path, 'untrusted bytes');
  assert.throws(() => readArchive(path), /wrong archive type or size/);
  truncateSync(path, 9_684_143);
  assert.throws(() => readArchive(path), /wrong Test262 archive digest/);
});

test('broad replay limits negative metadata and preserves ordered helpers', () => {
  const check = text => fields('/*---\r\n' + text + '\r\n---*/\r\nbody;');
  const header = 'flags: [generated, onlyStrict]\nincludes: [one.js, two.js]\nfeatures: [BigInt]';
  assert.deepEqual(check(header).meta, {
    flags: ['generated', 'onlyStrict'], includes: ['one.js', 'two.js'], features: ['BigInt'], clauses: [],
  });
  assert.deepEqual(check('negative:\n  phase: parse\n  type: SyntaxError').meta.negative,
    { phase: 'parse', type: 'SyntaxError' });
  for (const bad of ['negative:\n  phase: runtime\n  type: SyntaxError',
    'negative:\n  phase: parse\n  type: TypeError', 'flags: [onlyStrict]', 'locale: [en]',
    'includes:\n  - file.js']) assert.equal(check(header + '\n' + bad), null);
});

test('negative input never receives executable helpers or a completion marker', () => {
  const original = Buffer.from('test();\r\n// tail');
  const cache = new Map([['file', original]]);
  const row = { path: 'file', flags: [], includes: ['one', 'two'] };
  const negative = { ...row, negative: { phase: 'parse', type: 'SyntaxError' } };
  assert.deepEqual(prepare(cache, negative), Buffer.concat([Buffer.from('"use strict";\n'), original]));
  assert.deepEqual(prepare(cache, { ...negative, flags: ['module'] }), original);
  for (const name of ['assert.js', 'sta.js', 'one', 'two']) cache.set('harness/' + name, Buffer.from(name));
  assert.equal(prepare(cache, row).toString(),
    '"use strict";\nassert.js\n;\nsta.js\n;\none\n;\ntwo\n;\ntest();\r\n// tail\n;\n' +
    'export const __leanerTest262Completed = true;\n');
  const result = { status: 'failed' };
  assert.deepEqual(variants(row, result).map(r => r.status), ['failed', 'skipped']);
  for (const flag of ['module', 'onlyStrict']) {
    assert.deepEqual(variants({ ...row, flags: ['generated', flag] }, result).map(r => r.status), ['failed']);
  }
});

test('only a clean CLI syntax diagnostic satisfies a negative test', () => {
  const e = { code: 'JS_SYNTAX', message: 'Unexpected token', fileName: 'stdin.js', line: 2, column: 1 };
  const run = { status: 1, stdout: '', stderr: JSON.stringify([e]) };
  assert.deepEqual(parseResult(run), { status: 'passed', diagnostic: e });
  for (const bad of [{ status: 0, stderr: '' }, { signal: 'SIGSEGV' }, { stdout: 'partial' },
    { stderr: JSON.stringify([e, e]) }, { stderr: JSON.stringify([{ ...e, fileName: 'other.js' }]) },
    { stderr: JSON.stringify([{ ...e, line: 0 }]) }, { stderr: 'crash' }]) {
    assert.equal(parseResult({ ...run, ...bad }).status, 'failed');
  }
  assert.equal(parseResult({ ...run, stderr: '[{"code":"JS_UNSUPPORTED"}]' }).status, 'unsupported');
  assert.equal(parseResult({ ...run, error: { code: 'ETIMEDOUT' } }).status, 'blocked');
});

test('a partial, reordered, duplicated or timed-out Lean batch cannot pass', () => {
  const ok = '0 test262 completed\n';
  const fail = '1 test262 throw RangeError\n';
  const run = { status: 0, stdout: ok + fail, stderr: '' };
  const statuses = (r, expected = [undefined, undefined]) => readings(r, expected).map(x => x.status);
  assert.deepEqual(statuses(run), ['passed', 'failed']);
  assert.deepEqual(statuses(run, ['completed', 'throw RangeError']), ['passed', 'passed']);
  for (const stdout of [ok, ok + ok, fail + ok, ok + fail.trim(), ok + fail + ok]) {
    assert.deepEqual(statuses({ ...run, stdout }), ['failed', 'failed']);
  }
  assert.deepEqual(statuses({ ...run, stderr: 'warning' }), ['failed', 'failed']);
  assert.deepEqual(statuses({ ...run, error: { code: 'ETIMEDOUT' } }), ['blocked', 'blocked']);
});
