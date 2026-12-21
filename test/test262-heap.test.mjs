import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import {
  assemble, cases, files, metadata, readCache, repository, revision, selectionSha256,
} from './test262/heap/selection.mjs';
import { compilerError, observation, replay } from './test262/heap/replay.mjs';

test('heap replay fixes the selection and accounts for each mode without a cache', t => {
  assert.equal(selectionSha256, 'ceb97fe771f1e44d44df3284cf63b6b9502c4d65e6f19206a0b5045f463b5d97');
  assert.equal(files.length, 70);
  assert.equal(cases.filter(c => c.mode === 'module').length, 5);
  assert.equal(cases.filter(c => c.mode === 'onlyStrict').length, 1);
  const cache = mkdtempSync(join(tmpdir(), 'leaner-heap-'));
  t.after(() => rmSync(cache, { recursive: true, force: true }));
  const report = replay(cache);
  assert.deepEqual(report.counts, {
    passed: 0, failed: 0, unsupported: 0, blocked: 64, exhausted: 0, skipped: 58,
  });
  assert.ok(report.controls.every(c => c.status === 'blocked'));
  assert.ok(report.results.filter(c => c.status === 'skipped').every(c => c.variant === 'sloppy'));
  const path = cases[0].path;
  const file = join(cache, repository, revision, path);
  mkdirSync(dirname(file), { recursive: true });
  writeFileSync(file, 'throw new Error("altered input");');
  const { verified, rejected } = readCache(cache);
  assert.equal(rejected.get(path), 'mismatch');
  assert.ok(!verified.has(path));
});

test('heap replay preserves all source bytes and checks the selected metadata', () => {
  const sources = ['assert\r\n', 'sta', 'helper', '// test\n☃\r\n'].map(s => Buffer.from(s));
  assert.deepEqual(assemble(sources), Buffer.from(
    sources.map(s => s.toString() + '\n;\n').join('') + 'export const __leanerTest262Completed = true;\n'));
  const check = text => metadata(Buffer.from('/*---\n' + text + '\n---*/\n'), 'module',
    ['harness/one.js', 'harness/two.js']);
  const header = 'flags: [module]\nincludes: [one.js, two.js]';
  assert.deepEqual(check(header), header.split('\n'));
  assert.equal(check(header + '\nnegative:\n  phase: parse'), null);
  assert.equal(check(header.replace('module', 'async')), null);
  assert.equal(check(header.replace('one.js, two.js', 'two.js, one.js')), null);
  assert.equal(check('flags: [module]'), null);
});

test('heap replay distinguishes compiler rejections from syntax and process failures', () => {
  const error = code => ({ status: 1, stdout: '', stderr: JSON.stringify([{ code, message: code }]) });
  assert.equal(compilerError(error('JS_UNSUPPORTED')).status, 'unsupported');
  assert.equal(compilerError(error('JS_SYNTAX')).status, 'failed');
  assert.equal(compilerError({ ...error('JS_UNSUPPORTED'), stdout: 'partial' }).status, 'failed');
  assert.equal(compilerError({ status: 1, stderr: 'crash', stdout: '' }).status, 'failed');
  assert.equal(compilerError({ status: null, signal: 'SIGABRT' }).status, 'failed');
  assert.equal(compilerError({ error: { code: 'ENOENT' } }).status, 'blocked');
});

test('only a clean, complete Lean observation can pass a test', () => {
  const run = { status: 0, stdout: 'test262 completed\n', stderr: '' };
  assert.equal(observation(run).status, 'passed');
  const check = stdout => observation({ ...run, stdout }).status;
  assert.equal(check('test262 exhausted\n'), 'exhausted');
  assert.equal(check('test262 blocked unsupported intrinsic\n'), 'blocked');
  assert.equal(check('test262 throw RangeError\n'), 'failed');
  assert.equal(check('test262 uncaught object test262 completed\n'), 'failed');
  assert.equal(check('test262 bad-marker\n'), 'failed');
  assert.equal(check(''), 'failed');
  assert.equal(check(run.stdout.repeat(2)), 'failed');
  assert.equal(check('warning\n' + run.stdout), 'failed');
  assert.equal(observation({ ...run, status: 1 }).status, 'failed');
  assert.equal(observation({ ...run, stderr: 'warning' }).status, 'failed');
  assert.equal(observation({ ...run, status: null, signal: 'SIGSEGV' }).status, 'failed');
  assert.equal(observation({ ...run, error: { code: 'ETIMEDOUT' } }).status, 'blocked');
});
