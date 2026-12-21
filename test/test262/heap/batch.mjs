import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { sha256 } from '../../baseline/observe.mjs';
import {
  cli, cliArgs, compilerError, failure, leanArgs, observation, observer, options,
} from './replay.mjs';

const preamble = 'import Leaner.Source.Heap\n';
const scriptArgs = ['--script', '--json', '-'];
const compile = (input, script) => spawnSync(cli, script ? scriptArgs : cliArgs, { ...options, input });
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

export function parseTest(input, script = false) {
  return { inputSha256: sha256(input), ...parseResult(compile(input, script)) };
}

function validProgram(text, digest, script) {
  const goal = script ? 'script' : 'module';
  return text.startsWith(preamble + '\n-- ECMAScript ' + goal + ' SHA-256: ' + digest +
    '\nnamespace Generated\n') && text.endsWith('\nend Generated\n');
}

// A syntax-only run needs a positive control too. Otherwise a broken
// parser rejecting every program with JS_SYNTAX would satisfy the suite.
export function positiveSyntaxControl(input = Buffer.from('let x; { let x; }'), script = false) {
  const inputSha256 = sha256(input);
  const run = compile(input, script);
  if (!clean(run)) return { inputSha256, ...compilerError(run) };
  return validProgram(run.stdout, inputSha256, script)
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

// The compiler prints each closed Function value as one paragraph. Its
// declaration number can change between tests. Compare the entire value
// including strictness, spans and all bytecode (also closure indices).
// Only reuse earlier constants in this Lean file. Never share entry code,
// source arrays, states or worlds. Keep unknown forms verbatim.
const functionHeader = /^private def (ts_function[1-9]\d*) : _root_\.Leaner\.Source\.Heap\.Function :=$/;
const functionBody = /^  \{ name := [^\n]+, body := #\[\n(?:    \.[^\n]*,\n)*    \.ret\] \}$/;
export function shareFunctions(program, index, seen) {
  let shared = 0;
  const blocks = program.split('\n\n').map(block => {
    const end = block.indexOf('\n');
    const header = block.slice(0, end);
    const match = functionHeader.exec(header);
    const body = block.slice(end + 1);
    if (!match || !functionBody.test(body) || /\b(ts_function\d+|Generated)\b/.test(body)) return block;
    const earlier = seen.get(body);
    if (!earlier) seen.set(body, { index, name: match[1] });
    if (!earlier || earlier.index === index) return block;
    shared++;
    return header + '\n  _root_.Replay' + earlier.index + '.Generated.' + earlier.name;
  });
  return { program: blocks.join('\n\n'), shared };
}

// Remove repeated imports, then give each file its own namespace.
// Each #eval starts a fresh heap. Never accept partial output on a timeout.
export function executeBatch(items, { share = false, check = false, epochClock = false } = {}) {
  const seen = new Map();
  const results = [];
  const tasks = [];
  for (const item of items) {
    const digest = sha256(item.input);
    const result = { inputSha256: digest };
    results.push(result);
    const run = compile(item.input, item.script);
    if (!clean(run)) {
      Object.assign(result, compilerError(run));
      continue;
    }
    result.generatedSha256 = sha256(run.stdout);
    if (!validProgram(run.stdout, digest, item.script)) {
      Object.assign(result, { status: 'failed', reason: 'wrong generated module or source digest' });
      continue;
    }
    const i = tasks.length;
    const original = run.stdout.slice(preamble.length);
    let program = original;
    if (share) {
      const compact = shareFunctions(program, i, seen);
      program = compact.program;
      result.sharedFunctions = compact.shared;
    }
    let code = 'namespace Replay' + i + '\n' + program +
      observer(i + ' ', item.script, epochClock) + 'end Replay' + i + '\n';
    // Re-elaborate the original control program and check equality of
    // the complete program constants, independently of the observations.
    const compare = check && result.sharedFunctions > 0;
    if (compare) {
      code += 'namespace Separate' + i + '\n' + original + 'end Separate' + i + '\n' +
        'example : Replay' + i + '.Generated.ts_program = Separate' + i + '.Generated.ts_program := rfl\n';
    }
    tasks.push({ result, code, compare, expected: item.expected });
  }
  if (tasks.length) {
    const input = preamble + tasks.map(task => task.code).join('\n');
    const run = spawnSync(process.env.LEAN || 'lean', leanArgs, {
      ...options, input, env: { ...process.env, LEAN_PATH: resolve(options.cwd, '.lake/build/lib/lean') },
    });
    const batchSha256 = sha256(input);
    readings(run, tasks.map(task => task.expected)).forEach((row, i) => {
      Object.assign(tasks[i].result, { batchSha256, index: i }, row);
      if (tasks[i].compare && row.status === 'passed') tasks[i].result.checkedEquality = true;
    });
  }
  return results;
}
