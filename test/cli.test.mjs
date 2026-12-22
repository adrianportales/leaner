import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import {
  closeSync, linkSync, mkdtempSync, openSync, readFileSync, readdirSync, rmSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { cli } from './support.mjs';
import { observe } from './baseline/observe.mjs';

const source = 'export function flip(x: boolean): boolean { return !x; }';

function run(args, input = '', cwd, env = process.env) {
  const result = spawnSync(cli, args, {
    cwd, input, env, encoding: 'utf8', timeout: 75_000, windowsHide: true,
  });
  if (result.error) throw result.error;
  observe(args, input, result);
  return result;
}

function project(t) {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-cli-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  writeFileSync(join(dir, 'input.ts'), source);
  return dir;
}

test('help and version work without a source file', () => {
  const help = run(['--help']);
  assert.equal(help.status, 0, help.stderr);
  assert.match(help.stdout, /--check/);
  assert.match(help.stdout, /--numbers/);
  assert.match(help.stdout, /--project <PROJECT>/);
  assert.match(help.stdout, /--expect <DIGEST>/);
  assert.match(help.stdout, /--deployed <DIR>/);
  for (const operation of ['inventory', 'translate', 'freshness', 'elaborate', 'certify']) {
    assert.ok(help.stdout.includes('- ' + operation + ':'), operation);
  }
  const version = run(['--version']);
  assert.equal(version.status, 0, version.stderr);
  const pkg = JSON.parse(readFileSync(new URL('../package.json', import.meta.url), 'utf8'));
  assert.equal(version.stdout.trim(), pkg.version);
});

test('invalid options and ambiguous inputs produce usage errors', () => {
  for (const args of [
    [], ['--unknown', '-'], ['one.ts', 'two.ts'], ['-o'], ['--numbers', 'float', '-'],
    ['-o', 'first.lean', '--output', 'second.lean', '-'],
  ]) {
    const result = run(args);
    assert.equal(result.status, 2, result.stderr);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, /--help/);
  }
});

test('stdin and stdout preserve Lean output with custom compilation options', () => {
  const result = run(['--namespace', 'CI', '--numbers', 'int', '-'],
    'function twice(x: number): number { return x + x; }');
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.stderr, '');
  assert.match(result.stdout, /^namespace CI$/m);
  assert.match(result.stdout, /def .*twice.*Int/);
});

test('number defaults to the JS runtime and integer approximation remains explicit', () => {
  const text = 'export function delta(x: number): number { return x + 0.1; }';
  const result = run(['-'], text);
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /^import Leaner\.Runtime\.Number$/m);
  assert.match(result.stdout, /JS\.Number\.add/);
  assert.equal(run(['--numbers', 'js', '-'], text).stdout, result.stdout);
  for (const mode of ['reject', 'int']) {
    const rejected = run(['--numbers', mode, '-'], text);
    assert.equal(rejected.status, 1);
    assert.equal(rejected.stdout, '');
  }
});

test('check without a target validates stdin silently and reports translation errors', () => {
  const valid = run(['--check', '-'], source);
  assert.equal(valid.status, 0, valid.stderr);
  assert.equal(valid.stdout + valid.stderr, '');
  const invalid = run(['--check', '-'], 'function invalid(');
  assert.equal(invalid.status, 1);
  assert.equal(invalid.stdout, '');
  assert.match(invalid.stderr, /stdin\.ts:1:\d+/);
});

test('file output replaces a stale file and checks exact bytes without writing', (t) => {
  const dir = project(t);
  const output = join(dir, 'proof.lean');
  const args = ['input.ts', '-o', 'proof.lean'];
  const check = () => run([...args, '--check'], '', dir);
  const missing = check();
  assert.equal(missing.status, 1, missing.stderr);
  assert.match(missing.stderr, /proof\.lean/);
  assert.deepEqual(readdirSync(dir), ['input.ts']);

  writeFileSync(output, 'stale');
  const generated = run(args, '', dir);
  assert.equal(generated.status, 0, generated.stderr);
  assert.equal(generated.stdout + generated.stderr, '');
  const lean = readFileSync(output, 'utf8');
  assert.match(lean, /def .*flip/);
  assert.equal(check().status, 0);

  writeFileSync(output, lean + '\n');
  const stale = check();
  assert.equal(stale.status, 1, stale.stderr);
  assert.match(stale.stderr, /proof\.lean/);
  assert.equal(readFileSync(output, 'utf8'), lean + '\n');
  assert.deepEqual(readdirSync(dir).sort(), ['input.ts', 'proof.lean']);
});

test('a failed translation leaves the previous output intact and emits JSON diagnostics', (t) => {
  const dir = project(t);
  writeFileSync(join(dir, 'input.ts'), 'function broken(');
  const output = join(dir, 'old.lean');
  writeFileSync(output, 'unchanged');
  const result = run(['--json', 'input.ts', '-o', 'old.lean'], '', dir);
  assert.equal(result.status, 1);
  assert.equal(result.stdout, '');
  const [diagnostic] = JSON.parse(result.stderr);
  assert.equal(diagnostic.fileName, 'input.ts');
  assert.equal(diagnostic.line, 1);
  assert.ok(diagnostic.column > 0 && diagnostic.code && diagnostic.message);
  assert.equal(readFileSync(output, 'utf8'), 'unchanged');
});

test('the destination cannot refer to the input, even through an alias', (t) => {
  const dir = project(t);
  const aliases = ['./input.ts'];
  if (process.platform !== 'win32') {
    linkSync(join(dir, 'input.ts'), join(dir, 'alias.lean'));
    aliases.push('alias.lean');
  }
  for (const name of aliases) {
    const result = run(['input.ts', '-o', name], '', dir);
    assert.equal(result.status, 2, result.stderr);
    assert.match(result.stderr, /input/i);
    assert.equal(readFileSync(join(dir, name), 'utf8'), source);
  }
});

test('a file redirected to stdin cannot be overwritten by -o', (t) => {
  const dir = project(t);
  const path = join(dir, 'input.ts');
  const fd = openSync(path, 'r');
  try {
    const result = spawnSync(cli, ['-', '-o', path], {
      stdio: [fd, 'pipe', 'pipe'], encoding: 'utf8', timeout: 30_000, windowsHide: true,
    });
    assert.ifError(result.error);
    observe(['-', '-o', 'input.ts'], source, result);
    assert.equal(result.status, 2, result.stderr);
    assert.match(result.stderr, /input file/);
    assert.equal(readFileSync(path, 'utf8'), source);
  } finally {
    closeSync(fd);
  }
});

test('non-file destinations fail cleanly without leaving temporary files', (t) => {
  const dir = project(t);
  const result = run(['input.ts', '-o', '.'], '', dir);
  assert.equal(result.status, 2, result.stderr);
  assert.equal(result.stdout, '');
  assert.deepEqual(readdirSync(dir), ['input.ts']);
});

test('missing input and malformed UTF-8 fail before translation', (t) => {
  const dir = project(t);
  writeFileSync(join(dir, 'invalid.ts'), Buffer.concat([Buffer.from(source + '//'), Buffer.of(0xff)]));
  for (const name of ['missing.ts', 'invalid.ts']) {
    const result = run(['--json', name], '', dir);
    assert.equal(result.status, 2, result.stderr);
    assert.equal(result.stdout, '');
    const [diagnostic] = JSON.parse(result.stderr);
    assert.equal(diagnostic.fileName, name);
    assert.ok(diagnostic.code && diagnostic.message);
  }
});

test('--verify reports an unavailable Lean executable without writing or checking freshness', (t) => {
  const dir = project(t);
  const env = { ...process.env, LEAN: join(dir, 'missing-lean-executable') };
  const target = join(dir, 'output.lean');
  writeFileSync(target, 'previous');
  for (const extra of [[], ['--check']]) {
    const result = run(['--verify', '--json', 'input.ts', '-o', target, ...extra], '', dir, env);
    assert.equal(result.status, 2, result.stderr);
    assert.equal(result.stdout, '');
    const [diagnostic] = JSON.parse(result.stderr);
    assert.equal(diagnostic.code, 'CLI_LEAN');
    assert.match(diagnostic.message, /missing-lean-executable/);
    assert.equal(readFileSync(target, 'utf8'), 'previous');
  }
});

test('--verify checks the generated module in Lean before publishing', async (t) => {
  const probe = spawnSync(process.env.LEAN || 'lean', ['--version'], {
    encoding: 'utf8', timeout: 60_000,
  });
  if (probe.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
    return t.skip('Install Lean 4 or set LEAN to the executable path');
  }
  assert.ifError(probe.error);
  assert.equal(probe.status, 0, probe.stdout + probe.stderr);

  await t.test('the packaged runtime verifies outside the repository', t => {
    const dir = project(t);
    const r = run(['--verify', '-'], 'const zero = -0; const quotient = 1 / zero;', dir);
    assert.equal(r.status, 0, r.stderr);
    assert.match(r.stdout, /import Leaner.Runtime.Number/);
    assert.deepEqual(readdirSync(dir), ['input.ts']);
  });

  await t.test('valid output is published without verifier chatter', () => {
    const result = run(['--verify', '-'], source);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /def .*flip/);
    assert.equal(result.stderr, '');
    const checked = run(['--check', '--verify', '-'], source);
    assert.equal(checked.status, 0, checked.stderr);
    assert.equal(checked.stdout + checked.stderr, '');
  });

  await t.test('a collision in a pre-existing Lean namespace keeps the previous file', (t) => {
    const dir = project(t);
    const target = join(dir, 'output.lean');
    writeFileSync(target, 'previous');
    // Nat.succ already exists in Lean's prelude.
    const result = run(['--verify', '--namespace', 'Nat', '--json', '-o', target, '-'],
      'const succ = true;');
    assert.equal(result.status, 1, result.stderr);
    assert.equal(result.stdout, '');
    const [diagnostic] = JSON.parse(result.stderr);
    assert.equal(diagnostic.code, 'CLI_VERIFY');
    assert.match(diagnostic.message, /Nat\.succ/);
    assert.equal(readFileSync(target, 'utf8'), 'previous');
  });
});
