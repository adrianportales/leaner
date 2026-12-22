// Offline, bounded development replay. Node runs the CLI and Lean only.
// No Test262 source or harness is ever evaluated in the host JS runtime.
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { sha256 } from '../../baseline/observe.mjs';
import {
  assemble, cases, dependencies, files, license, metadata, readCache, repository, revision,
  selectionSha256, startup,
} from './selection.mjs';

const root = fileURLToPath(new URL('../../../', import.meta.url));
const cli = resolve(root, process.env.CARGO_TARGET_DIR || 'target', 'debug',
  process.platform === 'win32' ? 'leaner.exe' : 'leaner');
const limits = { fuel: 500_000, timeoutMs: 180_000, maxBuffer: 2 ** 21 };
const options = {
  cwd: root, encoding: 'utf8', windowsHide: true,
  timeout: limits.timeoutMs, maxBuffer: limits.maxBuffer, killSignal: 'SIGKILL',
};
const leanArgs = ['-j1', '--stdin'];
const cliArgs = ['--javascript', '--heap', '--json', '-'];
// Supply the optional clock only to a fresh entry state's world. Both
// entry paths use the original program, control flow and continuations.
const setEpochClock = `
  let start : State := match start with
    | .running ctx ctrl pending callers =>
        .running { ctx with world.host.clock := [0] } ctrl pending callers
    | state => state`;
const observer = (tag = '', script = false, epochClock = false) => `
open Leaner.Source.Heap

-- Test262Error instances carry an ordinary own message. Read just this
-- data descriptor from the final heap, never running user getters.
private def describeThrow (out : Outcome) (v : Val) : String := Id.run do
  if let some name := out.errorName then return "throw " ++ name
  let .obj id := v | return "uncaught primitive"
  let some (.data (.prim (.string text)) ..) := out.world.store.getOwn id (.name "message")
    | return "uncaught object"
  let summary := (text.take 256).map fun u =>
    if 32 ≤ u.toNat ∧ u.toNat < 0xd800 then Char.ofNat u.toNat else ' '
  return "uncaught object " ++ String.mk summary

#eval do
  let start := ${script ? 'Generated.ts_init' : 'readExport Generated.ts_program "__leanerTest262Completed"'}${epochClock ? setEpochClock : ''}
  let result := match run ${limits.fuel} start with
    | ([out], .done) => match out.result with
      | .returned (.prim (.bool true)) => "completed"
      | .returned _ => "bad-marker"
      | .threw v => describeThrow out v
    | (_, .blocked why _) => "blocked " ++ why
    | _ => "exhausted"
  IO.println ("${tag}test262 " ++ result)
`;

function failure(run, tool) {
  if (run.error) return { status: 'blocked', reason: tool + ' ' + run.error.code };
  if (run.signal) return { status: 'failed', reason: tool + ' ' + run.signal };
  const diagnostic = (run.stderr || run.stdout || '').trim().slice(0, 300);
  return { status: 'failed', reason: tool + ' exit ' + run.status + ' ' + diagnostic };
}

// Syntax errors and broken tool output must not be mistaken for unsupported
// features. No negative syntax or early-error tests are in this selection.
export function compilerError(run) {
  if (!run.error && !run.signal && run.status === 1 && run.stdout === '') {
    let errors;
    try { errors = JSON.parse(run.stderr); } catch { /* malformed diagnostic */ }
    if (Array.isArray(errors) && errors.length && errors.every(e => e?.code === 'JS_UNSUPPORTED')) {
      return { status: 'unsupported', reason: errors[0].message };
    }
  }
  return failure(run, 'leaner');
}

export function observation(run, expected = 'completed') {
  if (run.error || run.signal || run.status !== 0 || run.stderr) return failure(run, 'lean');
  const match = /^test262 ([^\r\n]+)\r?\n$/.exec(run.stdout);
  if (!match) return { status: 'failed', reason: 'invalid or extra Lean output' };
  const [, value] = match;
  if (value === 'exhausted') return { status: 'exhausted', reason: 'heap step limit' };
  if (value.startsWith('blocked ')) return { status: 'blocked', reason: value.slice(8) };
  if (value === expected) return { status: 'passed' };
  return { status: 'failed', reason: value };
}

function execute(input, expected) {
  const compiled = spawnSync(cli, cliArgs, { ...options, input });
  if (compiled.error || compiled.signal || compiled.status !== 0 || compiled.stderr) {
    return compilerError(compiled);
  }
  const moduleSha256 = sha256(input);
  const header = 'import Leaner.Source.Heap\n\n-- ECMAScript module SHA-256: ' + moduleSha256 + '\n';
  if (!compiled.stdout.startsWith(header)) {
    return { status: 'failed', reason: 'wrong generated module or source digest' };
  }
  const run = spawnSync(process.env.LEAN || 'lean', leanArgs, {
    ...options, input: compiled.stdout + observer(),
    env: { ...process.env, LEAN_PATH: resolve(root, '.lake/build/lib/lean') },
  });
  return { moduleSha256, generatedSha256: sha256(compiled.stdout), ...observation(run, expected) };
}

// A silent assertion, a swallowed throw, or state leaked from the previous
// module must prevent passing any upstream test. Controls are never counted.
const controls = [
  ['assertions', `
    function mustReject(operation) {
      try { operation(); } catch (e) { if (e instanceof Test262Error) return; throw e; }
      throw 'expected a failed Test262 assertion';
    }
    assert.sameValue(NaN, NaN);
    assert.throws(RangeError, () => { throw new RangeError(); });
    mustReject(() => assert.sameValue(+0, -0));
    const other = function RangeError() {};
    mustReject(() => assert.throws(RangeError, () => { throw new other(); }));
    globalThis.__leanerTest262Leak = 262;
    assert.sameValue(globalThis.__leanerTest262Leak, 262);
  `, 'completed'],
  ['isolation and uncaught throw', `
    if ('__leanerTest262Leak' in globalThis) throw 'shared realm';
    throw new RangeError();
  `, 'throw RangeError'],
];

export function replay(cache, selection = cases, progress = () => {}) {
  const { verified, rejected } = readCache(cache);
  const missing = paths => {
    const path = paths.find(path => rejected.has(path));
    if (path) return { status: 'blocked', reason: rejected.get(path) + ' ' + path };
  };
  const shared = missing([license, ...startup]);
  const prelude = startup.map(path => verified.get(path));
  const checks = controls.map(([name, body, expected]) => ({
    name, expected, ...(shared || execute(assemble([...prelude, Buffer.from(body)]), expected)),
  }));
  const ready = checks.every(row => row.status === 'passed');
  const results = [];
  for (const { path, sha256, mode, includes } of selection) {
    const unavailable = shared || missing([path, ...includes]);
    const variant = mode === 'module' ? 'module' : 'strict-script-as-module';
    const fields = verified.has(path) && metadata(verified.get(path), mode, includes);
    let outcome = unavailable;
    if (!outcome && !fields) outcome = { status: 'blocked', reason: 'unreviewed metadata' };
    if (!outcome && !ready) outcome = { status: 'blocked', reason: 'harness control failed' };
    if (!outcome) {
      outcome = execute(assemble([...prelude, ...includes.map(p => verified.get(p)), verified.get(path)]));
    }
    progress(path, outcome.status);
    results.push({ path, sha256, variant, metadata: fields || null, ...outcome });
    if (mode === 'script') {
      results.push({ path, sha256, variant: 'sloppy', status: 'skipped', reason: 'strict modules only' });
    }
  }
  const counts = { passed: 0, failed: 0, unsupported: 0, blocked: 0, exhausted: 0, skipped: 0 };
  for (const row of results) counts[row.status]++;
  return {
    kind: 'Test262HeapReplay', version: 1, execution: 'strict-module-with-local-harness',
    repository, revision, selectionSha256, dependencies, limits,
    controls: checks, selected: selection.length, counts, results,
  };
}

// The optional larger replay uses the same compiler invocation, observation
// and negative controls. Its batch tags are internal numeric indices.
export { cli, cliArgs, leanArgs, options, limits, observer, controls, failure };

function main(args) {
  if (args.length === 1 && args[0] === '--paths') {
    for (const path of files) console.log('test262-' + revision + '/' + path);
    return;
  }
  const [cache = 'target/corpus-cache', path] = args;
  const selection = path ? cases.filter(row => row.path === path) : cases;
  if (args.length > 2 || cache.startsWith('-') || !selection.length) {
    console.error('Usage: node test/test262/heap/replay.mjs [CACHE [TEST_PATH]] | --paths');
    process.exitCode = 2;
    return;
  }
  const report = replay(resolve(cache), selection, (path, status) => {
    if (process.stderr.isTTY) console.error(status, path);
  });
  console.log(JSON.stringify(report, null, 2));
  if (report.counts.passed !== selection.length) process.exitCode = 1;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main(process.argv.slice(2));
}
