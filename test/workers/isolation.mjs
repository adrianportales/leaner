// Verify the boundary using fixed, trusted controls. No corpus execution.
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import {
  chmodSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync,
} from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { digestFile, sha256 } from '../baseline/observe.mjs';
import profile from '../../specs/coverage/profile.json' with { type: 'json' };

const expected = {
  analysis: { status: 'ok', version: '5.9.3', scripts: 1, statements: 3,
    read: 'ERR_ACCESS_DENIED', write: 'ERR_ACCESS_DENIED' },
  javascript: { status: 'ok', phase: 'runtime', result: '$DONE' },
  lean: { version: '4.19.0', output: '' },
};

export function checkProbe(role, input, stdout) {
  assert.ok(Object.hasOwn(expected, role));
  const record = JSON.parse(stdout);
  assert.equal(stdout, JSON.stringify(record) + '\n');
  assert.deepEqual(record, {
    role, uid: 1000, privileges: '1', caps: '0000000000000000', interfaces: ['lo'],
    cpu: '100000 100000', memory: '536870912', swap: '0', pids: '64', scratch: 64 * 1024 ** 2,
    rootWrite: 'EROFS', inputWrite: 'EROFS', input, result: expected[role],
  });
  return record;
}

function fixtures(role) {
  if (role === 'lean') return { 'Probe.lean': 'example (b : Bool) : !!b = b := by cases b <;> rfl\n' };
  const control = readFileSync(new URL('control.mjs', import.meta.url));
  if (role === 'javascript') return { 'control.mjs': control };
  const compiler = readFileSync(new URL('../../node_modules/typescript/lib/typescript.js', import.meta.url));
  assert.equal(sha256(compiler), profile.versions.typescript.sha256['typescript.js']);
  return {
    'control.mjs': control, 'typescript.cjs': compiler, private: 'canary',
    'package.json': JSON.stringify({ scripts: { postinstall: 'touch /tmp/hook' } }),
    'index.ts': "import { writeFileSync } from 'node:fs';\nwriteFileSync('/tmp/init', 'ran');\nexport const x = 1;",
  };
}

function runProbe(dir, role, image, script) {
  const input = mkdtempSync(join(dir, 'input-'));
  const cid = join(dir, role + '.cid');
  try {
    const hashes = {};
    for (const [name, bytes] of Object.entries(fixtures(role))) {
      hashes[name] = sha256(bytes);
      writeFileSync(join(input, name), bytes);
      // A native Linux host may own the private run directory under another UID.
      if (process.platform === 'linux') chmodSync(join(input, name), 0o444);
    }
    if (process.platform === 'linux') chmodSync(input, 0o755);
    const stdout = execFileSync('docker', [
      'run', '--pull=never', '--rm', '--init', '--cidfile', cid, '--network=none',
      '--read-only', '--cap-drop=ALL', '--security-opt=no-new-privileges', '--user=1000:1000',
      '--cpus=1', '--memory=512m', '--memory-swap=512m', '--pids-limit=64',
      '--mount', 'type=bind,src=' + input + ',dst=/input,readonly',
      '--tmpfs', '/tmp:rw,noexec,nosuid,nodev,size=64m', '--workdir=/tmp', '-i', image,
      'env', '-i', 'PATH=/opt/lean/bin:/usr/local/bin:/usr/bin:/bin',
      'timeout', '-k', '2s', '20s', 'node', '--input-type=module', '-', role,
    ], { input: script, timeout: 45000, maxBuffer: 16384, encoding: 'utf8', windowsHide: true });
    const container = readFileSync(cid, 'utf8').trim();
    assert.match(container, /^[a-f0-9]{64}$/);
    for (const [name, hash] of Object.entries(hashes)) assert.equal(digestFile(join(input, name)), hash);
    return { container, ...checkProbe(role, hashes, stdout) };
  } finally {
    rmSync(input, { recursive: true, force: true });
  }
}

function main() {
  assert.equal(process.argv.length, 3, 'supply the image.id path from baseline:linux');
  const image = readFileSync(process.argv[2], 'utf8').trim();
  assert.match(image, /^sha256:[a-f0-9]{64}$/);
  const script = readFileSync(new URL('isolated.mjs', import.meta.url));
  const parent = fileURLToPath(new URL('../../target/isolation/', import.meta.url));
  mkdirSync(parent, { recursive: true });
  const dir = mkdtempSync(join(parent, 'run-'));
  const file = join(dir, 'report.json');
  const git = (...args) => execFileSync('git', args, { cwd: dir, encoding: 'utf8' }).trim();
  const report = {
    kind: 'IsolationReport', version: 1, scope: 'synthetic controls only', status: 'incomplete',
    revision: git('rev-parse', 'HEAD'), dirty: !!git('status', '--porcelain', '--untracked-files=no'),
    image, scriptSha256: sha256(script), driverSha256: digestFile(fileURLToPath(import.meta.url)),
    workers: Object.fromEntries(Object.keys(expected).map(role => [role, { status: 'skipped' }])),
  };
  const save = () => writeFileSync(file, JSON.stringify(report, null, 2) + '\n');
  console.log('IsolationReport', file);
  try {
    const seen = new Set();
    for (const role of Object.keys(expected)) {
      report.workers[role] = { status: 'running' };
      save();
      const observed = runProbe(dir, role, image, script);
      assert.ok(!seen.has(observed.container), 'reused worker');
      seen.add(observed.container);
      report.workers[role] = { status: 'passed', ...observed };
      save();
    }
    report.status = 'passed';
  } catch (error) {
    report.status = error.code === 'ENOENT' || error.status === 125 ? 'blocked' : 'failed';
    report.error = error.code ?? error.signal ?? error.status ?? error.name;
    for (const worker of Object.values(report.workers)) {
      if (worker.status === 'running') worker.status = report.status;
    }
    throw error;
  } finally {
    save();
    console.log(report.status, digestFile(file));
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
