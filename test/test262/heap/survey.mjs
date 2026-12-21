// Static selection only. No interaction with a JS parser, CLI or Lean.
// Keep 32 runtime cases from each of 23 families plus 32 with an
// explicit strict-only or module flag. Prefer distinct subdirectories
// to avoid overweighting generated series.
import assert from 'node:assert/strict';
import { sha256 } from '../../baseline/observe.mjs';
import { cases, license, startup } from './selection.mjs';

export const selectionDigest = '63d37096292b06fb47508e6808d5cac45734d9bd4d7facb2d14a801bcac81e85';
const builtins = [
  ['array', /^(Array|ArrayIteratorPrototype)$/],
  ['object', /^Object$/],
  ['proxy', /^Proxy$/],
  ['reflect', /^Reflect$/],
  ['map', /^(WeakMap|Map|MapIteratorPrototype)$/],
  ['set', /^(WeakSet|Set|SetIteratorPrototype)$/],
  ['iterator', /^Iterator$/],
  ['string', /^(String|StringIteratorPrototype)$/],
  ['regexp', /^RegExp$/],
  ['buffers', /^(ArrayBuffer|DataView)$/],
  ['typed', /^(TypedArray|TypedArrayConstructors)$/],
  ['shared', /^(Atomics|SharedArrayBuffer)$/],
  ['numeric', /^(BigInt|Number|Math|isFinite|isNaN|parseFloat|parseInt)$/],
  ['date-json', /^(Date|JSON)$/],
  ['function', /^(Function|Promise|.*Generator.*|AsyncFunction)$/],
  ['primitive-error', /^(Symbol|Boolean|Error|AggregateError|NativeErrors|ThrowTypeError)$/],
];
const language = [
  ['class', /\/(class|super|computed-property-names)\//],
  ['patterns', /\/(destructuring|assignment|rest-parameters|object|array)\//],
  ['generators', /\/(generator|async-generator|yield|async-function)\//],
  ['loops', /\/(for|for-of|for-in|while|do-while|break|continue)\//],
  ['expressions', /\/expressions\//],
  ['bindings', /\/(arguments-object|block-scope|statementList|function-code|statements)\//],
  ['tokens', /\/(asi|literals|identifiers|types|line-terminators|white-space)\//],
];
const helpers = new Set([
  'compareArray.js', 'propertyHelper.js', 'proxyTrapsHelper.js', 'testTypedArray.js',
  'isConstructor.js', 'decimalToHexString.js', 'testAtomics.js',
]);
const excluded = new Set([
  'Array.fromAsync', 'Atomics.pause', 'Atomics.waitAsync', 'Error.isError', 'Math.sumPrecise',
  'Temporal', 'WeakRef', 'FinalizationRegistry', 'cross-realm', 'explicit-resource-management',
  'hashbang', 'iterator-chunking', 'iterator-includes', 'iterator-sequencing', 'joint-iteration',
  'uint8array-base64', 'upsert', 'tail-call-optimization', 'dynamic-import', 'top-level-await',
]);

// Only admit the simple one-line flow lists and exact negative shape in
// this pinned archive. Unfamiliar shapes require review on a revision bump.
export function fields(text) {
  const match = /^\/\*---\r?\n([\s\S]*?)\r?\n---\*\/$/m.exec(text);
  if (!match) return null;
  const lines = match[1].split(/\r?\n/);
  const out = { clauses: [] };
  for (const key of ['flags', 'includes', 'features']) {
    const attrs = lines.filter(line => line.startsWith(key + ':'));
    if (!attrs.length) { out[key] = []; continue; }
    const list = /^\w+: *\[([a-zA-Z0-9_., -]*)\] *$/.exec(attrs[0]);
    if (attrs.length > 1 || !list) return null;
    out[key] = list[1] ? list[1].split(',').map(name => name.trim()) : [];
  }
  out.clauses = lines.filter(line => /^(esid|es5id|es6id):/.test(line));
  if (lines.some(line => line.startsWith('locale:'))) return null;
  if (lines.some(line => line.startsWith('negative:'))) {
    if (!/^negative: *\r?\n  phase: parse *\r?\n  type: SyntaxError *$/m.test(match[1])) return null;
    out.negative = { phase: 'parse', type: 'SyntaxError' };
  }
  return { meta: out, body: text.slice(match.index + match[0].length) };
}

function family(path, meta, body) {
  const module = meta.flags.includes('module');
  if (meta.negative) {
    if (meta.includes.length || !body.includes('$DONOTEVALUATE')) return;
    if (module) return 'syntax-module';
    // Exclude common places where a module-only parser can reject a
    // strict script for unrelated reasons (await, imports, HTML comments).
    if (/\b(await|import|export)\b|<!--|-->/.test(body)) return;
    if (path.includes('/expressions/')) return 'syntax-expressions';
    if (path.includes('/statements/')) return 'syntax-statements';
    if (path.includes('/literals/')) return 'syntax-literals';
    return 'syntax-other';
  }
  if (/\$262|\$DONE|\b(eval|globalThis|import)\b|\bfrom\s*["']\.\//.test(body)) return;
  if (!/\b(assert|Test262Error|verify\w+)\b/.test(body)) return;
  if (module) return 'modules';
  const [, category, feature] = path.split('/');
  const group = category === 'built-ins'
    ? builtins.find(([, re]) => re.test(feature))?.[0]
    : language.find(([, re]) => re.test(path))?.[0];
  return group && meta.flags.includes('onlyStrict') ? 'strict' : group;
}

const quotas = new Map([
  ...[...builtins, ...language].map(([name]) => [name, 32]), ['strict', 21], ['modules', 11],
  ['syntax-module', 32], ['syntax-expressions', 64], ['syntax-statements', 64],
  ['syntax-literals', 32], ['syntax-other', 64],
]);

function take(rows, count) {
  rows.sort((x, y) => x.rank < y.rank ? -1 : x.rank > y.rank ? 1 : 0);
  const seen = new Map();
  const ordered = rows.map(({ row }) => {
    const parent = row.path.slice(0, row.path.lastIndexOf('/'));
    const order = seen.get(parent) || 0;
    seen.set(parent, order + 1);
    return { row, order };
  });
  return ordered.sort((x, y) => x.order - y.order).slice(0, count).map(({ row }) => row);
}

export function sample(files) {
  const standard = files.get('features.txt').toString()
    .split('## Standard language features')[1].split('## Test-Harness Features')[0];
  const allowed = new Set(standard.match(/^[a-zA-Z0-9_.-]+/gm));
  const skip = new Set(cases.map(row => row.path));
  const pools = new Map([...quotas.keys()].map(name => [name, []]));
  const inventory = {};
  const count = name => { inventory[name] = (inventory[name] || 0) + 1; };
  for (const [path, bytes] of files) {
    if (!path.startsWith('test/')) continue;
    if (!/^test\/(built-ins|language)\//.test(path)) { count('otherDirectories'); continue; }
    if (!path.endsWith('.js') || path.includes('_FIXTURE')) { count('dependency'); continue; }
    if (skip.has(path)) { count('originalReplay'); continue; }
    if (bytes.length > 4096) { count('oversize'); continue; }
    const info = fields(bytes.toString());
    if (!info) { count('otherMetadata'); continue; }
    const { meta, body } = info;
    if (meta.flags.some(flag => !['module', 'onlyStrict', 'generated'].includes(flag))) {
      count('otherFlags'); continue;
    }
    if (meta.features.some(f => !allowed.has(f) || excluded.has(f))) { count('otherFeatures'); continue; }
    if (meta.includes.some(name => !helpers.has(name))) { count('otherHarness'); continue; }
    const group = family(path, meta, body);
    if (!group) { count('otherSource'); continue; }
    const row = { path, group, sha256: sha256(bytes), ...meta };
    pools.get(group).push({ row, rank: sha256('leaner-test262-heap-1\n' + path) });
    count('eligible');
  }
  const rows = [];
  const groups = {};
  for (const [name, n] of quotas) {
    const candidates = pools.get(name);
    const chosen = take(candidates, n);
    assert.equal(chosen.length, n, 'too few candidates in ' + name);
    groups[name] = { eligible: candidates.length, selected: chosen.length };
    rows.push(...chosen);
  }
  const deps = new Set([license, ...startup, ...rows.flatMap(row => row.includes.map(h => 'harness/' + h))]);
  const dependencies = Object.fromEntries([...deps].sort().map(path => [path, sha256(files.get(path))]));
  const selectionSha256 = sha256(JSON.stringify({ dependencies, rows }));
  assert.equal(selectionSha256, selectionDigest, 'changed Test262 selection');
  return { inventory, groups, dependencies, selectionSha256, rows };
}
