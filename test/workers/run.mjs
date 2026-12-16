import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';

const worker = fileURLToPath(new URL('control.mjs', import.meta.url));
const compiler = fileURLToPath(import.meta.resolve('typescript'));

// This test driver admits only the fixed synthetic probes in control.mjs.
export function probe(action, dir) {
  const cwd = mkdtempSync(join(tmpdir(), 'leaner-control-'));
  try {
    const reads = [worker];
    const args = [worker, action];
    if (action === 'capture') {
      reads.push(compiler, join(dir, 'package.json'), join(dir, 'index.ts'));
      args.push(compiler, dir);
    }
    if (action === 'harness') reads.push(join(cwd, 'harness.js'));
    const result = spawnSync(process.execPath, [
      '--permission', '--no-addons', '--max-old-space-size=128',
      ...reads.map(path => '--allow-fs-read=' + path), ...args,
    ], {
      cwd, env: {}, windowsHide: true, encoding: 'utf8', maxBuffer: 4096,
      timeout: action === 'suppressed' ? 1500 : 10_000, killSignal: 'SIGKILL',
    });
    if (result.error?.code === 'ETIMEDOUT') {
      return { status: result.stdout === '{"status":"pending"}\n' ? 'async-timeout' : 'worker-timeout' };
    }
    if (result.error?.code === 'ENOBUFS') return { status: 'output-limit' };
    if (result.error) return { status: 'worker-unavailable' };
    if (result.status !== 0) return { status: 'worker-crash' };
    if (result.stderr || !/^[^\n]+\n$/.test(result.stdout)) return { status: 'extra-output' };
    try {
      const message = JSON.parse(result.stdout);
      if (JSON.stringify(message) + '\n' !== result.stdout) return { status: 'extra-output' };
      return message;
    } catch {
      return { status: 'malformed-output' };
    }
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}
