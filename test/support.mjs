import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import ts from 'typescript';
import { observe } from './baseline/observe.mjs';

const root = fileURLToPath(new URL('../', import.meta.url));
export const cli = resolve(root, process.env.CARGO_TARGET_DIR || 'target', 'debug',
  process.platform === 'win32' ? 'leaner.exe' : 'leaner');

export function compile(source, { fileName = 'input.ts', namespace, numbers } = {}) {
  const args = ['--json'];
  if (namespace !== undefined) args.push('--namespace=' + namespace);
  if (numbers !== undefined) args.push('--numbers=' + numbers);
  const result = spawnSync(cli, [...args, '-'], {
    input: source, encoding: 'utf8', timeout: 60_000, windowsHide: true,
  });
  const badMode = numbers !== undefined && !['js', 'int', 'reject'].includes(numbers);
  // Argument parsing can reject a mode before Node finishes writing stdin.
  // Still require exit 2, empty stdout and the complete CLI_USAGE response.
  if (!(badMode && result.status === 2 && result.error?.code === 'EPIPE')) {
    assert.ifError(result.error);
  }
  observe([...args, '-'], source, result);
  if (result.status === 0) {
    assert.equal(result.stderr, '');
    return { ok: true, code: result.stdout };
  }
  assert.equal(result.stdout, '', 'a failure must never print a partial module');
  assert.equal(result.status, badMode ? 2 : 1, result.stderr);
  const diagnostics = JSON.parse(result.stderr);
  if (badMode) {
    assert.equal(diagnostics[0].code, 'CLI_USAGE', result.stderr);
  } else {
    // The CLI always names piped sources stdin.ts. Label each fixture for the caller.
    for (const d of diagnostics) {
      assert.equal(d.fileName, 'stdin.ts');
      d.fileName = fileName;
    }
  }
  return { ok: false, diagnostics };
}

export function translateJavaScript(source, args = []) {
  const run = spawnSync(cli, ['--javascript', ...args, '-'], {
    input: source, encoding: 'utf8', timeout: 60_000, maxBuffer: 16 * 1024 * 1024,
  });
  assert.ifError(run.error);
  assert.equal(run.status, 0, run.stderr);
  assert.equal(run.stderr, '');
  return run.stdout;
}

export function translate(source, options) {
  const result = compile(source, options);
  assert.ok(result.ok, JSON.stringify(result.diagnostics));
  return result.code;
}

// Only pass trusted repository fixtures. The compiler itself never executes input.
export async function executeFixture(source) {
  const js = ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext },
  }).outputText;
  return import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'));
}

// A single-file transpile preserves a runtime object for const enums. Use
// the full tsc pipeline for fixtures that depend on compile-time inlining.
export async function executeInlinedFixture(source) {
  const options = {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    types: [], strict: true, skipLibCheck: true, noEmitOnError: true,
  };
  const host = ts.createCompilerHost(options);
  const read = host.readFile;
  host.readFile = path => path === 'fixture.ts' ? source : read(path);
  const program = ts.createProgram(['fixture.ts'], options, host);
  let js;
  const result = program.emit(program.getSourceFile('fixture.ts'), (name, text) => {
    if (name.endsWith('.js')) js = text;
  });
  assert.equal(result.emitSkipped, false, result.diagnostics.map(d => d.messageText).join('\n'));
  assert.ok(js);
  return import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'));
}

export function verify(t, code) {
  const lean = spawnSync(process.env.LEAN || 'lean', ['--stdin'], {
    input: code, encoding: 'utf8', timeout: 60_000, windowsHide: true,
    env: { ...process.env, LEAN_PATH: resolve(root, '.lake/build/lib/lean') },
  });
  if (lean.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
    t.skip('Install Lean 4 or set LEAN to its executable path');
    return null;
  }
  assert.ifError(lean.error);
  const log = lean.stdout + lean.stderr;
  assert.equal(lean.status, 0, log + '\n' + code);
  assert.doesNotMatch(log, /declaration uses 'sorry'|sorryAx/);
  return log;
}
