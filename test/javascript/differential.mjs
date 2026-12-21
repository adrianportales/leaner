// Run on demand after npm ci, cargo build --locked and lake build Leaner.Source.Local.
//   node test/javascript/differential.mjs [decimal-seed]
// Only the closed, bounded grammar below can reach the Node reference engine.
// A matching finite sample provides test evidence for the generated definitions.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { inspect } from 'node:util';
import { sha256 } from '../baseline/observe.mjs';
import { translateJavaScript } from '../support.mjs';

const seedText = process.argv[2] ?? '20261221';
assert.ok(process.argv.length <= 3 && /^\d{1,10}$/.test(seedText) && Number(seedText) <= 0xffffffff,
  'Expected one unsigned 32-bit decimal seed');
const seed = Number(seedText);
let state = seed;
function pick(options) {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return options[Math.floor(state * options.length / 2 ** 32)];
}

const inputs = [
  [-0, 0], [0, -0], [NaN, 1], [Infinity, -Infinity], [Number.MIN_VALUE, 2],
  [1, 2], [-2, 1.5], [0n, 1n], [-3n, 0n], [9007199254740993n, 7n], [2n, 1], [1, 0n],
  [null, undefined], [undefined, true], [false, null], [true, ''], ['', 2], ['-0', '7'],
  ['3.5', -1], ['\ud800', '🚀'],
];
const helpers = `
function first(a) { return a; }
function fail(a) { throw a; }
function delta(a, b) { return a - b; }
function select(channel, result, a, b) {
  return channel === true ? a : channel === false ? b : result;
}
`;

// Re-run each expression to observe its value and each final cell separately.
// This preserves the type, sign of zero and exact UTF-16 of every observation.
const programs = [];
const locals = ['x', 'y'];
const cells = ['a[0]', 'a[1]'];
function add(family, body, channels = [null]) {
  const name = 'probe' + programs.length;
  programs.push({ family, name, channels, source: `export function ${name}(x, y, channel) { ${body} }` });
}
function probe(family, expr, refs = locals) {
  const setup = refs === cells ? 'const a = [x, y]; ' : '';
  add(family, `${setup}return select(channel, ${expr}, ${refs.join(', ')});`, [null, true, false]);
}

const update = v => pick([`++${v}`, `${v}++`, `--${v}`, `${v}--`]);
const assignments = ['=', '+=', '-=', '*=', '%=', '^=', '||=', '&&=', '??='];
function expression(refs, depth) {
  const v = pick(refs);
  if (depth === 0) return pick([v, update(v), `(${v} = ${pick(refs)})`, `first(${v})`]);
  const child = () => expression(refs, depth - 1);
  switch (pick(['set', 'test', 'binary', 'call', 'comma', 'lazy'])) {
    case 'set': return `(${v} ${pick(assignments)} ${child()})`;
    case 'test': return `(${v} ? ${child()} : ${child()})`;
    case 'binary': return `(${child()} ${pick(['+', '-', '%', '===', '<'])} ${child()})`;
    case 'call': return `${pick(['delta', 'first', 'Object.is'])}(${child()}, ${child()})`;
    case 'comma': return `(${child()}, ${child()})`;
    case 'lazy': return `(${child()} ${pick(['&&', '||', '??'])} ${child()})`;
  }
}

add('observer', 'return x;');
add('observer', 'throw x;');
for (const refs of [locals, cells]) {
  for (const op of assignments) {
    const target = pick(refs);
    probe('assignment', `(${target} ${op} (${update(target)}, ${expression(refs, 2)}))`, refs);
  }
  for (let i = 0; i < 10; i++) probe('nested', expression(refs, 3), refs);
  for (const op of ['&&', '||', '??']) {
    probe('short circuit', `(${refs[0]} ${op} (${update(refs[1])}, fail(${refs[1]})))`, refs);
  }
}
for (const op of ['&&=', '||=', '??=']) {
  add('const', `const z = x; return z ${op} (y++, y);`);
  add('shadow', `{ const r = (x ${op} y); let y = 1; return r; }`);
}
for (const fault of ['fail(y)', '1n / 0n', '+1n', 'BigInt("x")', 'late']) {
  add('argument order', `return first(x++, ${fault}, fail(x)); let late;`);
  add('recovery', `try { return delta(++x, ${fault}, x++); } catch { return x; } let late;`);
  add('finally', `try { return ${fault}; } finally { if (x) throw ++y; } let late;`);
}
add('arguments', 'return first(x++, first(++x, x++), ++x);');
add('shadow', 'let z = y; { if (x) return z; let z = x; y = z; } return y;');
add('switch', 'switch (x) { case 0: const z = y++; case 1: return z; default: return x; }');
add('switch', 'switch (x++) { case y++: return x; default: return y; case ++x: return y++; }');
add('iterator', 'let z; for (const x of [x, y]) z = x; return z;');
add('array read', 'const a = [x++, ++x, y]; let i = 0; return delta(a[i++], a[i]);');
add('array read', 'const a = [x, y]; return a.at(x, a[1] = ++y);');
add('array write', 'const a = [x, y]; for (const v of a) { if (v === x) ++a[1]; y = v; } return y;');

// Record control flow even when x and y finish unchanged. The two loop bounds
// are independent of the inputs and of all generated jumps and updates.
for (const jump of ['continue outer', 'continue alias', 'continue inner', 'break outer',
  'break inner', 'break block', 'return x', 'throw y']) {
  const cleanup = pick(['x++', 'if (y) break block', 'if (!x) continue outer', 'if (y) throw x']);
  add('labels', `let path = 0n;
  block: { outer: alias: for (let i = 0; first(i < 2); i++) {
    inner: for (const j of [0, 1]) {
      try { switch (j) {
        case 0: path = path * 10n + 1n; if (x) ${jump}; break;
        default: path = path * 10n + 2n; ++y;
      } }
      catch { path = path * 10n + 3n; x = y; }
      finally { path = path * 10n + 4n; ${cleanup}; }
    }
  } } return select(channel, path, x, y);`, [null, true, false]);
}

// Preserve IEEE-754 bits other than NaN payloads, which the value model collapses.
function bits(v) {
  if (Number.isNaN(v)) return 0x7ff8000000000000n;
  const b = Buffer.alloc(8);
  b.writeDoubleBE(v);
  return b.readBigUInt64BE();
}
const units = s => Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
function argument(v) {
  if (v === null || v === undefined) return '.' + v;
  if (typeof v === 'number') return `(.number (.ofBits ${bits(v)}))`;
  if (typeof v === 'bigint') return `(.bigint (${v}))`;
  if (typeof v === 'string') return `(.string [${units(v)}])`;
  assert.equal(typeof v, 'boolean');
  return `(.bool ${v})`;
}
function encode(v) {
  if (typeof v === 'number') return 'number ' + bits(v);
  if (typeof v === 'bigint') return 'bigint ' + v;
  if (typeof v === 'string') return 'string [' + units(v) + ']';
  return String(v);
}
function observe(fn, args) {
  let result;
  try { result = fn(...args); }
  catch (e) {
    if (!(e instanceof Error)) return 'throw ' + encode(e);
    assert.ok([ReferenceError, TypeError, SyntaxError, RangeError].includes(e.constructor), e);
    return 'fault ' + e.name;
  }
  return 'return ' + encode(result);
}

const source = helpers + programs.map(p => p.source).join('\n');
const generated = translateJavaScript(source);
const module = await import('data:text/javascript;base64,' + Buffer.from(source).toString('base64'));
assert.equal(Object.keys(module).length, programs.length);
const checks = [];
for (const p of programs) {
  for (const channel of p.channels) {
    for (const [x, y] of inputs) {
      const args = [x, y, channel];
      checks.push({ p, args, expected: observe(module[p.name], args) });
    }
  }
}

// Guard against empty or accidentally weakened selections and observer bugs.
assert.ok(checks.length >= 500, 'Too few differential cases');
const observed = new Set(checks.map(c => c.expected));
for (const required of [
  'return number 0', 'return number 9223372036854775808', 'return number 9221120237041090560',
  'return bigint 9007199254740993', 'return string [55296]', 'throw undefined', 'throw null',
  'fault RangeError', 'fault TypeError', 'fault ReferenceError', 'fault SyntaxError',
]) assert.ok(observed.has(required), 'Missing observation ' + required);

// The generated module runs once per input. No expected results reach Lean.
const harness = `
open Leaner.Source Leaner.Source.Local

def encode : Value → String
  | .undefined => "undefined"
  | .null => "null"
  | .bool b => toString b
  | .number x => "number " ++ toString x.toBits
  | .bigint i => "bigint " ++ toString i
  | .string s => "string [" ++ String.intercalate "," (s.map toString) ++ "]"

def observe (s : Stmt) : String :=
  match start s with
  | none => "invalid program"
  | some initial =>
    match machine.run 1000 initial with
    | ([.returned v], .done) => "return " ++ encode v
    | ([.threwValue v], .done) => "throw " ++ encode v
    | ([.threw .referenceError], .done) => "fault ReferenceError"
    | ([.threw .rangeError], .done) => "fault RangeError"
    | ([.threw .typeError], .done) => "fault TypeError"
    | ([.threw .syntaxError], .done) => "fault SyntaxError"
    | ([.threw .uriError], .done) => "fault URIError"
    | _ => "incomplete execution"

def inputs : List (List Value) := [
  ${inputs.map(pair => '[' + pair.map(argument) + ']').join(',\n  ')}]

def programs : List ((List Value → Stmt) × List Value) := [
  ${programs.map(p => `(Generated.${p.name}, [${p.channels.map(argument)}])`).join(',\n  ')}]

#eval do
  for (f, channels) in programs do
    for channel in channels do
      for args in inputs do
        IO.println (observe (f (args ++ [channel])))
`;
const lean = spawnSync(process.env.LEAN || 'lean', ['--stdin'], {
  input: generated + harness,
  env: { ...process.env, LEAN_PATH: fileURLToPath(new URL('../../.lake/build/lib/lean', import.meta.url)) },
  encoding: 'utf8', timeout: 120_000, maxBuffer: 16 * 1024 * 1024, windowsHide: true,
});
assert.ifError(lean.error);
assert.equal(lean.status, 0, (lean.stdout + lean.stderr).slice(0, 4000));
assert.equal(lean.stderr, '');
const actual = lean.stdout.trimEnd().split(/\r?\n/);
assert.equal(actual.length, checks.length, 'Missing or extra Lean output');
const failures = [];
for (const [i, { p, args, expected }] of checks.entries()) {
  if (actual[i] !== expected) {
    failures.push(`${p.family} ${p.name}${inspect(args)}\n${p.source}\nNode ${expected}, Lean ${actual[i]}`);
  }
}
assert.equal(failures.length, 0,
  `seed ${seed}, ${failures.length}/${checks.length} mismatches\n${failures.slice(0, 5).join('\n')}`);
console.log(JSON.stringify({
  seed, programs: programs.length, cases: checks.length,
  returns: actual.filter(s => s.startsWith('return ')).length,
  throws: actual.filter(s => s.startsWith('throw ')).length,
  faults: actual.filter(s => s.startsWith('fault ')).length,
  source: sha256(source), generated: sha256(generated),
  harness: sha256(harness), observations: sha256(actual.join('\n')),
}));
