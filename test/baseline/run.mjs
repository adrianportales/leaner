// Run from a checkout with locked dependencies installed. Each invocation
// creates an empty build tree, never consuming local target/ or .lake/ output.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import {
  cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync,
} from 'node:fs';
import { cpus, release, tmpdir, totalmem } from 'node:os';
import { basename, delimiter, dirname, isAbsolute, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import profile from '../../specs/coverage/profile.json' with { type: 'json' };
import sources from '../proofs/sources.json' with { type: 'json' };
import expected from './expected.json' with { type: 'json' };
import { checkFiles, checkJavaScriptReport, checkNode, checkRust, checkTraces, embeddedModules, readTraces } from './check.mjs';
import { digestFile, sha256 } from './observe.mjs';
import { startTreeMemory } from './process-memory.mjs';
import { checkProofReport } from '../proofs/audit.mjs';

const root = fileURLToPath(new URL('../../', import.meta.url));
const exe = name => process.platform === 'win32' ? name + '.exe' : name;
const examples = [
  ['Quota', 'examples/Quota.ts', 'examples/Quota.lean'],
  ['Numbers', 'examples/Numbers.ts', 'examples/Numbers.lean'],
  ['VSCode', 'examples/vscode/uint.ts', 'examples/vscode/VSCodeUInt.lean'],
];
const required = ['inputs', 'tools', 'build', 'install', 'rust', 'runtime', 'node',
  ...examples.map(([name]) => name), 'lake', 'javascript', 'proofs'];
const report = {
  kind: 'BaselineReport', version: 1, id: randomUUID(), started: new Date().toISOString(),
  status: 'incomplete', profile: profile.key, scope: 'compatibility and generated-definition checks',
  environment: {
    platform: process.platform, arch: process.arch, release: release(), cpu: cpus()[0]?.model,
    cores: cpus().length, ramBytes: totalmem(), ...Intl.DateTimeFormat().resolvedOptions(),
  },
  lanes: Object.fromEntries(required.map(name => [name, 'skipped'])),
  commands: [], tools: {}, limitations: [
    'Fresh source and output trees share an installed toolchain and dependency cache.',
    'peakKiB records individual Node test process maxima, excluding their children.',
    'Linux tree RSS samples include runner, sampler and descendants. Non-atomic scans can miss peaks and count shared pages repeatedly.',
    'No upstream conformance, translation preservation or release qualification.',
  ],
};
const output = join(root, 'target', 'baseline', report.id + '.json');
mkdirSync(dirname(output), { recursive: true });
const save = () => writeFileSync(output, JSON.stringify(report, null, 2) + '\n');
console.log('BaselineReport', output);
const env = { ...process.env, LEANER_REQUIRE_LEAN: '1' };
// Rust's adapter calls "node" by name. Windows environment keys ignore case.
const pathKey = Object.keys(env).find(key => key.toUpperCase() === 'PATH');
env[pathKey] = dirname(process.execPath) + delimiter + process.env.PATH;
for (const key of ['LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT', 'NODE_PATH', 'NODE_OPTIONS',
  'LEANER_BASELINE_DIR', 'LEANER_INSTALLED_CLI', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER']) delete env[key];

let scratch, checkout, lane;
function check(name, work) {
  lane = name;
  report.lanes[name] = 'running';
  save();
  console.log('Checking', name);
  work();
  report.lanes[name] = 'passed';
  save();
}

function run(command, args, cwd = checkout, options = {}, captureOutput) {
  const before = performance.now();
  const child = spawnSync(command, args, {
    cwd, env, windowsHide: true, encoding: 'utf8', maxBuffer: 16 * 1024 ** 2,
    timeout: 600_000, killSignal: 'SIGKILL', ...options,
  });
  const { status, signal, error, stdout = '', stderr = '' } = child;
  report.commands.push({
    lane, command: basename(command), args: args.map(a => a.replaceAll(scratch, '<worker>')),
    status, signal, elapsedMs: Math.round(performance.now() - before),
    stdoutSha256: sha256(stdout ?? ''), stderrSha256: sha256(stderr ?? ''),
  });
  if (captureOutput) captureOutput(stdout ?? '');
  if (error) throw error;
  if (status !== 0) throw new Error([command, ...args].join(' ') + '\n' + (stdout + stderr).slice(-6000));
  return stdout;
}

function tool(name, program) {
  const path = isAbsolute(program) ? program :
    process.env.PATH.split(delimiter).map(dir => join(dir, exe(program))).find(p => existsSync(p));
  if (!path) throw new Error('Missing ' + name);
  report.tools[name] = { version: run(path, ['--version']).trim(), sha256: digestFile(path) };
  return path;
}

function capture() {
  scratch = mkdtempSync(join(tmpdir(), 'leaner-'));
  checkout = join(scratch, 'réplique');
  const checker = process.env.LEANER_TYPESCRIPT || join(root, 'node_modules/typescript');
  assert.ok(isAbsolute(checker), 'LEANER_TYPESCRIPT must be absolute');
  report.revision = run('git', ['rev-parse', 'HEAD'], root).trim();
  report.dirty = !!run('git', ['status', '--porcelain', '--untracked-files=no'], root).trim();
  const files = run('git', ['ls-files', '-z'], root).split('\0').filter(Boolean);
  report.inputs = {};
  for (const file of files) {
    const bytes = readFileSync(join(root, file));
    const target = join(checkout, file);
    mkdirSync(dirname(target), { recursive: true });
    writeFileSync(target, bytes);
    report.inputs[file] = sha256(bytes);
  }
  checkFiles(checkout, sources);
  checkFiles(checkout, { 'src/typescript.cjs': profile.versions.adapterSha256 });
  const ts = profile.versions.typescript;
  const pins = { 'package.json': '822ef7ca6452205657b6288b066481ecf508bfbf43455d715cf7d3ec457561e6' };
  for (const [file, digest] of Object.entries(ts.sha256)) pins['lib/' + file] = digest;
  checkFiles(checker, pins);
  env.LEANER_TYPESCRIPT = join(checkout, 'node_modules/typescript');
  cpSync(checker, env.LEANER_TYPESCRIPT, { recursive: true });
  checkFiles(env.LEANER_TYPESCRIPT, pins);
  report.tools.typescript = { version: ts.version, files: pins };
  const acorn = process.env.LEANER_ACORN || join(root, 'node_modules/acorn');
  assert.ok(isAbsolute(acorn), 'LEANER_ACORN must be absolute');
  const acornPins = {
    'package.json': '9e422c8225c9cc4c774e9a9392d0ecac7f766b46122ef2db99db0fc4bbedc247',
    'dist/acorn.js': 'fdb08546776ec6228b03e8d02b40d4ab3255bae5f401adba7ff5dad927ac5c9c',
  };
  checkFiles(acorn, acornPins);
  env.LEANER_ACORN = join(checkout, 'node_modules/acorn');
  cpSync(acorn, env.LEANER_ACORN, { recursive: true });
  checkFiles(env.LEANER_ACORN, acornPins);
  report.tools.acorn = { version: '8.15.0', files: acornPins };
  env.CARGO_TARGET_DIR = join(checkout, 'target');
}

function reproduce() {
  check('inputs', capture);
  let cargo, lake, installed;
  check('tools', () => {
    tool('node', process.execPath);
    // PATH can contain rustup and elan proxies. Identify the selected tools and
    // invoke the real Lean even in a fresh directory with no elan configuration.
    const sysroot = run('rustc', ['--print', 'sysroot']).trim();
    const rustBin = join(sysroot, 'bin');
    const rust = name => existsSync(join(rustBin, exe(name))) ? join(rustBin, exe(name)) : name;
    cargo = tool('cargo', rust('cargo'));
    env.RUSTC = tool('rustc', rust('rustc'));
    const prefix = run(env.LEAN || 'lean', ['--print-prefix']).trim();
    env.LEAN = tool('lean', join(prefix, 'bin', exe('lean')));
    assert.ok(report.tools.lean.version.includes('version ' + profile.versions.lean + ','), 'wrong Lean');
    lake = tool('lake', join(dirname(env.LEAN), exe('lake')));
  });
  check('build', () => {
    run(cargo, ['build', '--locked']);
    tool('debug', join(env.CARGO_TARGET_DIR, 'debug', exe('leaner')));
  });
  check('install', () => {
    const prefix = join(scratch, 'installed');
    run(cargo, ['install', '--locked', '--offline', '--path', '.', '--root', prefix]);
    installed = tool('release', join(prefix, 'bin', exe('leaner')));
    env.LEANER_INSTALLED_CLI = installed;
  });
  check('rust', () => {
    const log = run(cargo, ['test', '--locked']);
    report.rustPassed = checkRust(log);
    report.rustTests = [...log.matchAll(/^test (.+) \.\.\. ok$/gm)].map(m => m[1]).sort();
    assert.ok(report.rustTests.includes('installed_cli_matches_the_library_from_an_unrelated_directory'));
  });
  check('runtime', () => {
    // Account for the probe and both cold-build budgets in build-runtime.mjs.
    run(process.execPath, ['test/build-runtime.mjs'], checkout, { timeout: 1_020_000 });
    report.embedded = embeddedModules(readFileSync(join(checkout, 'src/runtime.rs'), 'utf8'), sources);
  });
  check('node', () => {
    const suites = readdirSync(join(checkout, 'test')).filter(f => f.endsWith('.test.mjs')).sort();
    const traces = join(scratch, 'traces');
    const memory = join(scratch, 'memory');
    mkdirSync(traces);
    mkdirSync(memory);
    const tap = run(process.execPath, ['--import', './test/baseline/memory.mjs', '--test',
      '--test-reporter=tap', ...suites.map(f => 'test/' + f)], checkout, {
      // This is the budget for the entire suite, including all Lean
      // subprocesses. Individual fixtures retain their own deadlines.
      timeout: 2_400_000,
      env: { ...env, LEANER_BASELINE_DIR: traces, LEANER_MEMORY_DIR: memory },
    }, output => {
      report.fixtures = readTraces(traces);
      report.nodeTests = [...output.matchAll(/^\s*ok \d+ - (.+)$/gm)].map(m => m[1]).sort();
      const lines = output.split(/\r?\n/);
      report.nodeFailures = lines.filter(line => /^\s*not ok |# SKIP/.test(line));
      if (report.nodeFailures.length) {
        // A long TAP run can place its first failure far beyond the tail
        // retained in the command error. Preserve the cause with the name.
        report.nodeFailureDetails = lines.flatMap((line, i) =>
          /^\s*not ok /.test(line)
            ? [lines.slice(i, i + 12).join('\n').replaceAll(scratch, '<worker>').slice(0, 1500)]
            : []);
      }
      report.peakKiB = Object.fromEntries(readdirSync(memory).map(s => [s, Number(readFileSync(join(memory, s)))]));
    });
    report.node = checkNode(tap);
    assert.deepEqual(Object.keys(report.peakKiB).sort(), suites);
    checkTraces(report.fixtures, expected);
  });
  const cwd = join(scratch, 'unrelated');
  mkdirSync(cwd);
  report.examples = {};
  for (const [name, source, target] of examples) check(name, () => {
    const args = ['--namespace', name, '--verify', '--check', join(checkout, source), '-o', join(checkout, target)];
    run(installed, args, cwd, { env: {
      PATH: env[pathKey], SystemRoot: process.env.SystemRoot,
      TEMP: process.env.TEMP, TMP: process.env.TMP, TMPDIR: process.env.TMPDIR,
      LEAN: env.LEAN, LEANER_TYPESCRIPT: env.LEANER_TYPESCRIPT,
    } });
    report.examples[name] = { source: report.inputs[source], output: digestFile(join(checkout, target)) };
  });
  check('lake', () => run(lake, ['build']));
  check('javascript', () => {
    // Exercise the installed binary in a directory with no package tree or
    // Lake outputs. The certificate must be checked before freshness.
    const source = 'examples/javascript/same.js';
    const target = 'examples/javascript/Same.lean';
    run(installed, ['--namespace', 'Same', '--certify', '--check',
      join(checkout, source), '-o', join(checkout, target)], cwd, { env: {
      PATH: env[pathKey], SystemRoot: process.env.SystemRoot,
      TEMP: process.env.TEMP, TMP: process.env.TMP, TMPDIR: process.env.TMPDIR,
      LEAN: env.LEAN, LEANER_ACORN: env.LEANER_ACORN,
    } });
    report.examples.Same = { source: report.inputs[source], output: digestFile(join(checkout, target)) };
    run(lake, ['build', 'JavaScriptProofs']);
    const audit = run(lake, ['env', 'lean', 'test/javascript-audit.lean']);
    const roots = audit.trim().split(/\r?\n/);
    const differential = JSON.parse(run(process.execPath, ['test/javascript/differential.mjs']));
    report.javascript = { roots, differential };
    checkJavaScriptReport(report);
  });
  check('proofs', () => {
    run(process.execPath, ['test/audit-proofs.mjs', '--json'], checkout, {}, stdout => {
      if (stdout) report.proof = JSON.parse(stdout);
    });
    checkProofReport(report);
  });
  assert.ok(required.every(name => report.lanes[name] === 'passed'));
  report.status = 'passed';
}

const finishMemory = await startTreeMemory();
try {
  reproduce();
} catch (error) {
  report.status = 'failed';
  if (report.lanes[lane] === 'running') report.lanes[lane] = 'failed';
  report.error = error.message;
  console.error(error);
  process.exitCode = 1;
} finally {
  report.processTreeMemory = await finishMemory();
  report.finished = new Date().toISOString();
  save();
  if (scratch) rmSync(scratch, { recursive: true, force: true, maxRetries: 3 });
  console.log(report.status, digestFile(output));
}
