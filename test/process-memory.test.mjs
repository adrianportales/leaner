import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import { once } from 'node:events';
import { existsSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { createSampler, startTreeMemory } from './baseline/process-memory.mjs';

test('tree RSS sums each reachable process once per sample, including children of other threads', t => {
  const proc = mkdtempSync(join(tmpdir(), 'leaner-proc-'));
  t.after(() => rmSync(proc, { recursive: true, force: true }));
  function task(pid, tid, children) {
    const dir = join(proc, String(pid), 'task', String(tid));
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'children'), children);
  }
  function entry(pid, parent, rss, children = '') {
    task(pid, pid, children);
    writeFileSync(join(proc, String(pid), 'status'), `PPid:\t${parent}\nVmRSS:\t  ${rss} kB\n`);
  }
  const sample = createSampler(1, proc);
  const missing = sample();
  assert.equal(missing.status, 'unavailable');
  assert.equal(missing.sampledPeakKiB, null);
  assert.equal(missing.reason, 'ENOENT');
  entry(1, 0, 100, '2 ');
  task(1, 11, '2 3 ');
  entry(2, 1, 20, '4 ');
  entry(3, 1, 30);
  entry(4, 2, 40);
  entry(5, 0, 2000);
  const first = sample();
  assert.equal(first.sampledPeakKiB, 190);
  assert.equal(first.processesAtPeak, 4);
  entry(1, 0, 5, '2 ');
  entry(4, 2, 100);
  assert.equal(sample().sampledPeakKiB, 190);

  // An incomplete scan or reparented process must not inflate the peak.
  entry(4, 2, 'unknown');
  assert.equal(sample().status, 'partial');
  entry(4, 5, 10000);
  const partial = sample();
  assert.equal(partial.status, 'partial');
  assert.equal(partial.samples, 2);
  assert.equal(partial.omittedSamples, 3);
  assert.equal(partial.sampledPeakKiB, 190);
});

test('baseline memory covers the live runner tree or identifies unsupported platforms', async t => {
  if (process.platform !== 'linux') {
    const finish = await startTreeMemory();
    const result = await finish();
    assert.equal(result.status, 'unavailable');
    assert.equal(result.sampledPeakKiB, null);
    return;
  }
  // Hold both descendants alive until the worker completes its initial scan.
  const code = 'process.stdin.resume(); process.stdout.write("ready")';
  const child = spawn(process.execPath, ['-e', `
    const { spawnSync } = require('node:child_process');
    spawnSync(process.execPath, ['-e', ${JSON.stringify(code)}], { stdio: 'inherit' });
  `]);
  const closed = once(child, 'close');
  t.after(async () => {
    child.stdin.end();
    await closed;
  });
  await once(child.stdout, 'readable');
  assert.ok(child.stdout.read());
  const finish = await startTreeMemory();
  const result = await finish();
  // procfs may expose the runner's children file but deny descendant reads.
  if (result.status === 'unavailable') {
    const missingProc = result.reason === 'ENOENT' && !existsSync(`/proc/self/task/${process.pid}/children`);
    assert.ok(missingProc || ['EACCES', 'EPERM', 'ERR_ACCESS_DENIED'].includes(result.reason), result.reason);
    assert.ok(result.omittedSamples > 0);
    assert.equal(result.samples, 0);
    assert.equal(result.sampledPeakKiB, null);
    assert.equal(result.processesAtPeak, null);
    t.diagnostic('Linux procfs unavailable (' + result.reason + ')');
    return;
  }
  // A thread exiting mid-scan can invalidate a walk. A complete walk must
  // still have observed the two descendants held open by this test.
  assert.equal(result.status, result.omittedSamples ? 'partial' : 'sampled');
  assert.ok(result.samples >= 1);
  assert.ok(result.sampledPeakKiB > 0);
  assert.ok(result.processesAtPeak >= 3);
});
