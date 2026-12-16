import assert from 'node:assert/strict';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { checkProbe } from './workers/isolation.mjs';
import { readImageId } from './baseline/linux/image.mjs';

test('offline replay accepts only a single local image digest', t => {
  const dir = mkdtempSync(join(tmpdir(), 'image-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const file = join(dir, 'image.id');
  assert.throws(() => readImageId(file), { code: 'ENOENT' });
  const id = 'sha256:' + 'a'.repeat(64);
  for (const value of ['', 'ubuntu:latest', id.slice(0, -1), id + '\n' + id]) {
    writeFileSync(file, value);
    assert.throws(() => readImageId(file));
  }
  writeFileSync(file, id + '\r\n');
  assert.equal(readImageId(file), id);
});

const analysis = {
  role: 'analysis', uid: 1000, privileges: '1', caps: '0000000000000000',
  interfaces: ['lo'], cpu: '100000 100000', memory: '536870912', swap: '0', pids: '64',
  scratch: 67108864, rootWrite: 'EROFS', inputWrite: 'EROFS',
  input: { 'control.mjs': 'a'.repeat(64) },
  result: { status: 'ok', version: '5.9.3', scripts: 1, statements: 3,
    read: 'ERR_ACCESS_DENIED', write: 'ERR_ACCESS_DENIED' },
};
const check = record => checkProbe('analysis', analysis.input, JSON.stringify(record) + '\n');

test('worker observations must match the requested limits and read-only inputs', () => {
  assert.deepEqual(check(analysis), analysis);
  for (const change of [
    { uid: 0 }, { privileges: '0' }, { caps: '0000000000000001' }, { interfaces: ['lo', 'eth0'] },
    { cpu: 'max 100000' }, { memory: 'max' }, { swap: 'max' }, { pids: 'max' },
    { scratch: 2 ** 30 }, { rootWrite: 'allowed' }, { inputWrite: 'allowed' },
    { input: {} }, { input: { 'control.mjs': 'b'.repeat(64) } }, { role: 'javascript' },
    { result: { ...analysis.result, read: 'allowed' } }, { result: { status: 'ok' } },
  ]) assert.throws(() => check({ ...analysis, ...change }));
});

test('a truncated or extra response cannot satisfy an isolation probe', () => {
  const message = JSON.stringify(analysis);
  for (const output of ['', message, message + '\n\n', message + '\n' + message + '\n']) {
    assert.throws(() => checkProbe('analysis', analysis.input, output));
  }
});
