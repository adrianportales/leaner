// Local QA-05 calibration. Only startup through file publication is timed.
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import {
  existsSync, lstatSync, mkdirSync, mkdtempSync, realpathSync, renameSync, rmSync,
  statSync, writeFileSync,
} from 'node:fs';
import { createRequire } from 'node:module';
import { cpus, release, tmpdir, totalmem } from 'node:os';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import profile from '../../specs/coverage/profile.json' with { type: 'json' };
import sources from '../proofs/sources.json' with { type: 'json' };
import { checkFiles } from './check.mjs';
import { digestFile } from './observe.mjs';

const root = fileURLToPath(new URL('../../', import.meta.url));
const checker = join(root, 'node_modules/typescript');
const input = 'examples/Quota.ts';
const expected = 'examples/Quota.lean';
const minimum = 30;
const timeout = 60_000;

export function summarize(samples) {
  assert.ok(samples.length >= minimum, 'insufficient measurements');
  const sorted = samples.toSorted((a, b) => a - b);
  for (const ms of sorted) assert.ok(Number.isFinite(ms) && ms > 0, 'invalid duration');
  const n = sorted.length;
  const mid = Math.floor(n / 2);
  return {
    count: n,
    medianMs: n % 2 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2,
    p95Ms: sorted[Math.ceil(n * 0.95) - 1], worstMs: sorted.at(-1),
  };
}

export function measureQuota(cwd, cli, index, run = spawnSync) {
  const output = 'Quota-' + index + '.lean';
  const path = join(cwd, output);
  assert.ok(!existsSync(path), 'output already exists');
  const args = ['--namespace', 'Quota', join(root, input), '-o', path];
  const options = {
    cwd, timeout, killSignal: 'SIGKILL', windowsHide: true, encoding: 'utf8',
    env: {
      PATH: dirname(process.execPath), LEANER_TYPESCRIPT: checker,
      SystemRoot: process.env.SystemRoot, TEMP: process.env.TEMP,
      TMP: process.env.TMP, TMPDIR: process.env.TMPDIR,
    },
  };
  const start = performance.now();
  const child = run(cli, args, options);
  const elapsedMs = performance.now() - start;
  if (child.error) throw child.error;
  assert.equal(child.status, 0, 'CLI exit ' + (child.signal ?? child.status) + ' ' + child.stderr);
  assert.equal(child.stdout + child.stderr, '', 'unexpected CLI output');
  assert.ok(lstatSync(path).isFile(), 'non-file output');
  checkFiles(cwd, { [output]: sources[expected] });
  return elapsedMs;
}

const identify = file => ({ bytes: statSync(file).size, sha256: digestFile(file) });
const version = command => execFileSync(command, ['--version'], { cwd: root, encoding: 'utf8' }).trim();

function checkInputs() {
  const git = (...args) => execFileSync('git', args, { cwd: root, encoding: 'utf8' }).trim();
  assert.equal(git('status', '--porcelain', '--untracked-files=no'), '', 'tracked changes');
  const files = {
    [input]: '0235721fdaee774926093558f7995a4d6ae543f20f77232bf5360eaf47dda729',
    [expected]: sources[expected], 'src/typescript.cjs': profile.versions.adapterSha256,
  };
  const ts = profile.versions.typescript;
  const pins = { 'package.json': '822ef7ca6452205657b6288b066481ecf508bfbf43455d715cf7d3ec457561e6' };
  for (const [file, digest] of Object.entries(ts.sha256)) pins['lib/' + file] = digest;
  checkFiles(root, files);
  checkFiles(checker, pins);
  assert.equal(createRequire(import.meta.url).resolve(checker), realpathSync(join(checker, 'lib/typescript.js')));
  return { revision: git('rev-parse', 'HEAD'), files, typescript: { version: ts.version, files: pins } };
}

function main() {
  const report = {
    kind: 'QuotaLatencyReport', version: 1, status: 'incomplete', started: new Date().toISOString(),
    environment: {
      platform: process.platform, arch: process.arch, release: release(),
      cpu: cpus()[0]?.model, cores: cpus().length, ramBytes: totalmem(),
    },
    scope: 'Fresh installed CLI and checker processes through Quota file output. OS caches shared. No Lean verification or release qualification.',
    requested: minimum, timeoutMs: timeout, samplesMs: [],
  };
  const file = join(root, 'target', 'latency', randomUUID() + '.json');
  mkdirSync(dirname(file), { recursive: true });
  const save = () => {
    writeFileSync(file + '.tmp', JSON.stringify(report, null, 2) + '\n');
    renameSync(file + '.tmp', file);
  };
  console.log('QuotaLatencyReport', file);
  let scratch;
  try {
    report.inputs = checkInputs();
    report.inputBytes = statSync(join(root, input)).size;
    report.outputBytes = statSync(join(root, expected)).size;
    report.tools = {
      node: { version: process.version, ...identify(process.execPath) },
      cargo: version('cargo'), rustc: version('rustc'),
    };
    save();
    scratch = mkdtempSync(join(tmpdir(), 'leaner-latency-'));
    const prefix = join(scratch, 'install');
    execFileSync('cargo', ['install', '--offline', '--locked', '--path', '.', '--root', prefix], {
      cwd: root, stdio: 'inherit', timeout: 600_000,
      env: { ...process.env, CARGO_TARGET_DIR: join(scratch, 'build') },
    });
    const cli = join(prefix, 'bin', process.platform === 'win32' ? 'leaner.exe' : 'leaner');
    report.tools.cli = { version: version(cli), ...identify(cli) };
    const cwd = join(scratch, 'unrelated');
    mkdirSync(cwd);
    for (let i = 0; i < minimum; i++) {
      report.samplesMs.push(measureQuota(cwd, cli, i));
      save();
    }
    assert.deepEqual(checkInputs(), report.inputs);
    assert.equal(digestFile(cli), report.tools.cli.sha256);
    assert.equal(digestFile(process.execPath), report.tools.node.sha256);
    report.summary = summarize(report.samplesMs);
    report.status = 'passed';
    console.log(report.summary);
  } catch (error) {
    report.status = 'failed';
    report.error = error.message;
    console.error(error);
    process.exitCode = 1;
  } finally {
    report.finished = new Date().toISOString();
    save();
    console.log(report.status, digestFile(file));
    if (scratch) rmSync(scratch, { recursive: true, force: true, maxRetries: 3 });
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
