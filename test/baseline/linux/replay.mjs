// Local replay of trusted committed code on two disposable Linux workers.
// The image build can fetch tools. The workers have no mounts or network.
import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { once } from 'node:events';
import {
  closeSync, mkdirSync, mkdtempSync, openSync, readFileSync, unlinkSync, writeFileSync,
} from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { compareReports } from '../compare.mjs';
import { digestFile } from '../observe.mjs';

const root = fileURLToPath(new URL('../../../', import.meta.url));
const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' }).trim();
const revision = git('rev-parse', 'HEAD');
assert.equal(git('status', '--porcelain', '--untracked-files=no'), '', 'commit tracked changes before replay');
const parent = join(root, 'target', 'baseline-linux');
mkdirSync(parent, { recursive: true });
const dir = mkdtempSync(join(parent, revision.slice(0, 8) + '-'));
const bundle = join(dir, 'source.bundle');
const imageFile = join(dir, 'image.id');
console.log('Linux replay', revision, dir);
execFileSync('docker', ['build', '--file', 'test/baseline/linux/Dockerfile', '--iidfile', imageFile, '.'],
  { cwd: root, stdio: 'inherit' });
const image = readFileSync(imageFile, 'utf8').trim();
assert.match(image, /^sha256:[0-9a-f]{64}$/);

const run = `
  cat > source.bundle
  git -c advice.detachedHead=false clone --quiet source.bundle checkout >&2
  cd checkout
  npm ci --offline --ignore-scripts --no-audit --no-fund >&2
  result=0
  node test/baseline/run.mjs >&2 || result=$?
  cat target/baseline/*.json
  exit "$result"
`;

async function worker(label) {
  const cid = join(dir, label + '.cid');
  const file = join(dir, label + '.json');
  const input = openSync(bundle, 'r');
  const output = openSync(file, 'wx');
  try {
    const child = spawn('docker', [
      'run', '--rm', '--init', '--cidfile', cid, '--network=none', '--cap-drop=ALL',
      '--security-opt=no-new-privileges', '--pids-limit=1024', '--cpus=4', '--memory=6g',
      '-i', image, 'timeout', '-k', '10s', '25m', 'sh', '-ec', run,
    ], { cwd: root, stdio: [input, output, 'inherit'] });
    const [code, signal] = await once(child, 'close');
    assert.equal(code, 0, label + ' worker failed (' + (signal ?? code) + '), see ' + file);
  } finally {
    closeSync(input);
    closeSync(output);
  }
  const report = JSON.parse(readFileSync(file));
  assert.equal(report.revision, revision);
  assert.equal(report.environment.platform, 'linux');
  const container = readFileSync(cid, 'utf8').trim();
  assert.match(container, /^[0-9a-f]{64}$/);
  return { report, container, sha256: digestFile(file) };
}

git('bundle', 'create', bundle, 'HEAD');
try {
  const results = await Promise.allSettled(['first', 'second'].map(worker));
  const workers = results.map(result => {
    if (result.status === 'rejected') throw result.reason;
    return result.value;
  });
  assert.notEqual(workers[0].container, workers[1].container);
  const comparison = {
    image, workers: workers.map(({ container, sha256 }) => ({ container, sha256 })),
    ...compareReports(...workers.map(w => w.report)),
  };
  writeFileSync(join(dir, 'comparison.json'), JSON.stringify(comparison, null, 2) + '\n');
  console.log(comparison);
} finally {
  unlinkSync(bundle);
}
