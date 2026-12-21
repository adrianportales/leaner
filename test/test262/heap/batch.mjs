import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { sha256 } from '../../baseline/observe.mjs';
import {
  cli, cliArgs, compilerError, failure, leanArgs, observation, observer, options,
} from './replay.mjs';

const preamble = 'import Leaner.Source.Heap\n';
const compile = input => spawnSync(cli, cliArgs, { ...options, input });
const clean = run => !run.error && !run.signal && run.status === 0 && run.stderr === '';

// This parser reports syntax and early errors together. No harness,
// marker or Lean evaluator participates in a negative parse test.
export function parseResult(run) {
  if (run.status === 1 && !run.error && !run.signal && run.stdout === '') {
    let errors;
    try { errors = JSON.parse(run.stderr); } catch { /* invalid tool response */ }
    const [e] = Array.isArray(errors) ? errors : [];
    if (e?.code === 'JS_SYNTAX' && errors.length === 1 && e.fileName === 'stdin.js' &&
        typeof e.message === 'string' && e.message.length > 0 &&
        Number.isSafeInteger(e.line) && e.line > 0 && Number.isSafeInteger(e.column) && e.column > 0) {
      return { status: 'passed', diagnostic: e };
    }
  }
  return clean(run)
    ? { status: 'failed', reason: 'expected SyntaxError, compiler accepted the input' }
    : compilerError(run);
}

export function parseTest(input) {
  return { inputSha256: sha256(input), ...parseResult(compile(input)) };
}

function validModule(text, digest) {
  return text.startsWith(preamble + '\n-- ECMAScript module SHA-256: ' + digest +
    '\nnamespace Generated\n') && text.endsWith('\nend Generated\n');
}

// A syntax-only run needs a positive control too. Otherwise a broken
// parser rejecting every program with JS_SYNTAX would satisfy the suite.
export function positiveSyntaxControl() {
  const input = Buffer.from('let x; { let x; }');
  const inputSha256 = sha256(input);
  const run = compile(input);
  if (!clean(run)) return { inputSha256, ...compilerError(run) };
  return validModule(run.stdout, inputSha256)
    ? { inputSha256, generatedSha256: sha256(run.stdout), status: 'passed' }
    : { inputSha256, status: 'failed', reason: 'wrong control module or source digest' };
}

export function readings(run, expected) {
  if (!clean(run)) return expected.map(() => failure(run, 'lean'));
  const lines = run.stdout.split(/\r?\n/);
  const valid = lines.pop() === '' && lines.length === expected.length &&
    lines.every((line, i) => line.startsWith(i + ' test262 '));
  if (!valid) return expected.map(() => ({ status: 'failed', reason: 'invalid Lean batch output' }));
  return lines.map((line, i) => observation({
    status: 0, stdout: line.slice(line.indexOf(' ') + 1) + '\n', stderr: '',
  }, expected[i]));
}

// Generated declarations remain intact, including their source bytes and
// digest. Remove only repeated imports and give each file its own namespace.
// Each #eval starts a fresh heap. Never accept partial output on a timeout.
export function executeBatch(items) {
  const results = [];
  const tasks = [];
  for (const item of items) {
    const digest = sha256(item.input);
    const result = { inputSha256: digest };
    results.push(result);
    const run = compile(item.input);
    if (!clean(run)) {
      Object.assign(result, compilerError(run));
      continue;
    }
    result.generatedSha256 = sha256(run.stdout);
    if (!validModule(run.stdout, digest)) {
      Object.assign(result, { status: 'failed', reason: 'wrong generated module or source digest' });
      continue;
    }
    const i = tasks.length;
    const code = 'namespace Replay' + i + '\n' + run.stdout.slice(preamble.length) +
      observer(i + ' ') + 'end Replay' + i + '\n';
    tasks.push({ result, code, expected: item.expected });
  }
  if (tasks.length) {
    const input = preamble + tasks.map(task => task.code).join('\n');
    const run = spawnSync(process.env.LEAN || 'lean', leanArgs, {
      ...options, input, env: { ...process.env, LEAN_PATH: resolve(options.cwd, '.lake/build/lib/lean') },
    });
    const batchSha256 = sha256(input);
    readings(run, tasks.map(task => task.expected)).forEach((row, i) => {
      Object.assign(tasks[i].result, { batchSha256, index: i }, row);
    });
  }
  return results;
}
