// Trusted synthetic probes only. Sent over stdin to a fresh container per role.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  existsSync, readFileSync, readdirSync, statfsSync, writeFileSync,
} from 'node:fs';

const role = process.argv[2];
const read = path => readFileSync(path, 'utf8').trim();
const limit = name => read('/sys/fs/cgroup/' + name + '.max');
const status = read('/proc/self/status');
function tryWrite(dir) {
  try {
    writeFileSync(dir + '/write', 'canary', { flag: 'wx' });
    return 'allowed';
  } catch (error) {
    return error.code;
  }
}

function execute(command, args) {
  const child = spawnSync(command, args, {
    encoding: 'utf8', env: {}, timeout: 10000, killSignal: 'SIGKILL', maxBuffer: 4096,
  });
  assert.ifError(child.error);
  assert.equal(child.status, 0, child.stderr);
  assert.equal(child.stderr, '');
  return child.stdout;
}

assert.deepEqual(Object.keys(process.env), ['PATH']);
assert.equal(process.cwd(), '/tmp');
const mount = read('/proc/self/mountinfo').split('\n').find(line => line.split(' ')[4] === '/tmp');
assert.match(mount, / - tmpfs /);
for (const option of ['rw', 'noexec', 'nosuid', 'nodev']) {
  assert.ok(mount.split(' ')[5].split(',').includes(option));
}
const { bsize, blocks } = statfsSync('/tmp');
writeFileSync('/tmp/worker', role, { flag: 'wx' });
const observation = {
  role, uid: process.getuid(),
  privileges: /^NoNewPrivs:\s+(\d+)$/m.exec(status)?.[1],
  caps: /^CapEff:\s+([0-9a-f]+)$/m.exec(status)?.[1],
  interfaces: readdirSync('/sys/class/net').sort(), cpu: limit('cpu'), memory: limit('memory'),
  swap: limit('memory.swap'), pids: limit('pids'), scratch: blocks * bsize,
  rootWrite: tryWrite('/home/ubuntu'), inputWrite: tryWrite('/input'),
  input: Object.fromEntries(readdirSync('/input').sort().map(name =>
    [name, createHash('sha256').update(readFileSync('/input/' + name)).digest('hex')])),
};

if (role === 'lean') {
  const lean = '/opt/lean/bin/lean';
  const version = execute(lean, ['--version']);
  assert.match(version, /version 4\.19\.0,/);
  observation.result = { version: '4.19.0', output: execute(lean, ['/input/Probe.lean']) };
} else {
  const analysis = role === 'analysis';
  const files = ['control.mjs', ...analysis ? ['package.json', 'index.ts', 'typescript.cjs'] : []];
  const stdout = execute(process.execPath, [
    '--permission', '--no-addons', '--max-old-space-size=128',
    ...files.map(name => '--allow-fs-read=/input/' + name),
    '/input/control.mjs', ...analysis ? ['capture', '/input/typescript.cjs', '/input'] : ['async'],
  ]);
  observation.result = JSON.parse(stdout);
  assert.equal(stdout, JSON.stringify(observation.result) + '\n');
}
assert.equal(existsSync('/tmp/hook') || existsSync('/tmp/init'), false);
console.log(JSON.stringify(observation));
