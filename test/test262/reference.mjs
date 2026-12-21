// Development reference only. Nothing from the cache executes on the host.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { sha256 } from '../baseline/observe.mjs';
import { readImageId } from '../baseline/linux/image.mjs';
import { account, cases, inventory } from '../corpus/inventory.mjs';
import { verifyCache } from '../corpus/verify-cache.mjs';
import { bigintCases, digest, inspectBigInt } from './bigint-selection.mjs';

// The Node stage of test/baseline/linux/Dockerfile, with no compiler needed.
const image = 'sha256:bb1bfa8eeb0ecbb463fc52f1b689d147b73f53cc57ab6cf0d22eb27504e27070';
const worker = readFileSync(new URL('division-worker.mjs', import.meta.url), 'utf8');
const bigint = process.argv[2] === '--bigint';
const selection = bigint ? bigintCases : cases.filter(c => c.checkLines);
const variants = selection.flatMap(c => c.variants);
const results = variants.map(({ id, mode }) => ({ id, mode, status: 'skipped' }));
const report = {
  kind: bigint ? 'Test262BigIntReference' : 'Test262DivisionReference',
  version: 1, scope: 'Node.js reference only',
  image, workerSha256: sha256(worker), selectionSha256: bigint ? digest : inventory.digest,
  inputs: selection.map(({ original, license, dependencies }) => ({ original, license, dependencies })),
  results,
};

function runVariant(bytes, variant, result) {
  const { original, dependencies } = selection.find(c => c.id === variant.originalId);
  const scripts = [...dependencies, original].map(({ sha256 }) => bytes.get(sha256).toString('utf8'));
  if (variant.mode === 'strict') scripts[2] = '"use strict";\n' + scripts[2];
  result.executedSha256 = sha256(scripts[2]);
  const proc = spawnSync('docker', [
    'run', '--pull=never', '--rm', '--init', '--network=none', '--read-only', '--cap-drop=ALL',
    '--security-opt=no-new-privileges', '--user=1000:1000', '--cpus=1', '--memory=512m',
    '--memory-swap=512m', '--pids-limit=64', '--tmpfs', '/tmp:rw,noexec,nosuid,nodev,size=64m',
    '--workdir=/tmp', '--entrypoint=/usr/bin/env', '-i', 'node:22-bookworm-slim@' + image,
    '-i', '/usr/bin/timeout', '-k', '2s', '12s', '/usr/local/bin/node', '--permission',
    '--no-addons', '--max-old-space-size=128', '--input-type=module', '-e', worker,
  ], {
    input: JSON.stringify({ scripts, mode: variant.mode }), encoding: 'utf8', windowsHide: true,
    timeout: 30000, maxBuffer: 8192, killSignal: 'SIGKILL',
  });
  if (proc.error?.code === 'ENOENT' || proc.status === 125) return 'docker-unavailable';
  if (proc.error?.code === 'ETIMEDOUT' || proc.status === 124) return 'timeout';
  if (proc.error || proc.status !== 0 || proc.stderr) return 'worker-failure';
  let record;
  try {
    record = JSON.parse(proc.stdout);
  } catch {
    return 'invalid-report';
  }
  if (JSON.stringify(record) + '\n' !== proc.stdout ||
      record.executedSha256 !== result.executedSha256 ||
      !/^v22\.\d+\.\d+$/.test(record.node) || !record.v8) return 'invalid-report';
  result.node = record.node;
  result.v8 = record.v8;
  return ['pass', 'harness-failure', 'reference-failure'].includes(record.status)
    ? record.status : 'invalid-report';
}

function main(cache, imageFile) {
  // Freeze the allowlist independently of future changes to the inventory.
  assert.equal(inventory.digest, 'dee136eb5cf2c61cdd25f55cd8a1ee488adddd81aa16cf525beb653359116c9a');
  assert.equal(variants.length, bigint ? 44 : 8);
  if (imageFile && readImageId(imageFile) !== image) return { status: 'failed', reason: 'image-mismatch' };
  const bytes = new Map();
  const { files } = verifyCache(resolve(cache), bytes);
  if (bigint) files.push(...inspectBigInt(resolve(cache), bytes));
  const paths = selection.flatMap(c => [c.original, c.license, ...c.dependencies]);
  const invalid = files.filter(f => paths.some(p => p.path === f.path && p.sha256 === f.sha256)
    && f.status !== 'verified');
  if (invalid.length) {
    report.unverified = invalid.map(({ path, status }) => ({ path, status }));
    return invalid.some(f => f.status !== 'missing')
      ? { status: 'failed', reason: 'invalid-input' } : { status: 'blocked', reason: 'missing-input' };
  }
  for (const [index, variant] of variants.entries()) {
    const result = results[index];
    const status = runVariant(bytes, variant, result);
    if (status === 'docker-unavailable') return { status: 'blocked', reason: status };
    if (status === 'pass' || status === 'reference-failure' || status === 'harness-failure') {
      result.status = status;
    } else {
      result.status = 'exhausted';
      result.reason = status;
    }
  }
  return { status: results.every(r => r.status === 'pass') ? 'passed' : 'failed' };
}

try {
  const args = process.argv.slice(bigint ? 3 : 2);
  if (!args[0] || args.length > 2) throw new Error('usage');
  Object.assign(report, main(...args));
} catch (error) {
  report.status = error.code === 'ENOENT' ? 'blocked' : 'failed';
  report.reason = error.code ?? error.name;
}
report.counts = account(variants, results);
console.log(JSON.stringify(report, null, 2));
if (report.status !== 'passed') process.exitCode = 1;
