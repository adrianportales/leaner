import { spawn } from 'node:child_process';
import { once } from 'node:events';
import {
  appendFileSync, closeSync, openSync, readFileSync, renameSync,
} from 'node:fs';
import { join } from 'node:path';

// Keep stderr and incomplete stdout even if a worker dies before its report.
// Each worker gets its own read position in the same source bundle.
export async function capturePair(dir, command, argsFor) {
  async function capture(label) {
    const log = join(dir, label + '.log');
    const file = join(dir, label + '.json');
    const partial = file + '.partial';
    const stdio = [];
    let code, signal;
    try {
      stdio.push(openSync(join(dir, 'source.bundle'), 'r'));
      stdio.push(openSync(partial, 'wx'));
      stdio.push(openSync(log, 'wx'));
      const child = spawn(command, argsFor(label), { stdio });
      [code, signal] = await once(child, 'close');
    } finally {
      for (const fd of stdio) closeSync(fd);
    }
    appendFileSync(log, '\nWorker exit ' + (signal ?? code) + '\n');
    let report;
    try {
      report = JSON.parse(readFileSync(partial));
    } catch (error) {
      if (!(error instanceof SyntaxError)) throw error;
      throw new Error('exit ' + (signal ?? code) + ', incomplete report, see ' + log);
    }
    renameSync(partial, file);
    if (code !== 0) throw new Error('exit ' + (signal ?? code) + ', see ' + log);
    return { label, file, report };
  }

  const labels = ['first', 'second'];
  const results = await Promise.allSettled(labels.map(capture));
  const errors = results.flatMap((r, i) =>
    r.status === 'rejected' ? [labels[i] + ' worker: ' + r.reason.message] : []);
  if (errors.length) throw new Error(errors.join('\n'));
  return results.map(r => r.value);
}
