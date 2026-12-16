import { readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { parentPort, Worker, workerData } from 'node:worker_threads';

const intervalMs = 100;
const unavailable = reason => ({
  status: 'unavailable', intervalMs, samples: 0, omittedSamples: 0,
  sampledPeakKiB: null, processesAtPeak: null, reason,
});

// Walk only descendants. Each thread can spawn its own children, but VmRSS
// is shared by threads, so read it once per process. Discard incomplete walks.
function snapshot(rootPid, proc) {
  const seen = new Set();
  function visit(pid, parent) {
    if (seen.has(pid)) return 0;
    seen.add(pid);
    const dir = join(proc, pid);
    const status = readFileSync(join(dir, 'status'), 'utf8');
    if (parent && /^PPid:\s+(\d+)$/m.exec(status)?.[1] !== parent) {
      throw new Error('process parent changed');
    }
    const rss = /^VmRSS:\s+(\d+) kB$/m.exec(status);
    if (!rss) throw new Error('missing VmRSS');
    let kib = Number(rss[1]);
    for (const tid of readdirSync(join(dir, 'task'))) {
      const children = readFileSync(join(dir, 'task', tid, 'children'), 'utf8');
      for (const child of children.match(/\d+/g) ?? []) kib += visit(child, pid);
    }
    return kib;
  }
  const kib = visit(String(rootPid));
  return { kib, processes: seen.size };
}

export function createSampler(rootPid, proc = '/proc') {
  const result = unavailable();
  return () => {
    try {
      const { kib, processes } = snapshot(rootPid, proc);
      if (result.samples === 0 || kib > result.sampledPeakKiB) {
        result.sampledPeakKiB = kib;
        result.processesAtPeak = processes;
      }
      result.samples++;
    } catch (error) {
      result.reason ??= error.code ?? error.message;
      result.omittedSamples++;
    }
    if (result.samples) result.status = result.omittedSamples ? 'partial' : 'sampled';
    return result;
  };
}

// The baseline blocks its main event loop in spawnSync. Run the sampler in
// the same process on a separate thread, including its cost in the result.
if (workerData === 'baseline-memory') {
  const sample = createSampler(process.pid);
  sample();
  const timer = setInterval(sample, intervalMs);
  parentPort.postMessage('ready');
  parentPort.once('message', () => {
    clearInterval(timer);
    parentPort.postMessage(sample());
  });
}

export async function startTreeMemory() {
  if (process.platform !== 'linux') return () => unavailable('requires Linux procfs');
  let worker;
  try {
    worker = new Worker(new URL(import.meta.url), { workerData: 'baseline-memory', execArgv: [] });
  } catch (error) {
    return () => unavailable(error.code ?? 'worker creation failed');
  }
  const ready = Promise.withResolvers();
  const finished = Promise.withResolvers();
  worker.on('message', message => {
    if (message === 'ready') ready.resolve();
    else finished.resolve(message);
  });
  worker.once('error', error => finished.resolve(unavailable(error.code ?? 'worker error')));
  worker.once('exit', () => {
    ready.resolve();
    finished.resolve(unavailable('worker exited without a result'));
  });
  await ready.promise;
  return () => {
    worker.postMessage('stop');
    return finished.promise;
  };
}
