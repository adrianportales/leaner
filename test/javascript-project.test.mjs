// A closed project with a re-export. Use the reviewed tables as data,
// then feed the captured JS bytes directly into the linker and Lean.
import test from 'node:test';
import { run } from './project/harness.mjs';
import assert from 'node:assert/strict';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { sha256 } from './baseline/observe.mjs';
import { verifyJavaScript } from './test262/bigint.mjs';
import { expressions, words } from './test262/division.mjs';
import { translateJavaScript, verify } from './support.mjs';

const bytes = readFileSync(new URL('./test262/conversions.json', import.meta.url));
assert.equal(sha256(bytes), '6283bec086e59894fae87317f416d448f57a48d8b644df81d946ba7ea7c07e38');

function word(n) {
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(n);
  return bits.toString('hex');
}

// Each source line is one function. Check that the emit retained every
// declaration in order and pass the captured bytes unchanged to the linker.
function linkProject(t, names, source) {
  assert.equal(new Set(names).size, names.length);
  const entry = 'export { ' + names.join(', ') + ' } from "./numbers.js";\n';
  const { bundle, facts } = run({
    roots: ['main.ts'], files: { 'main.ts': entry, 'numbers.ts': source },
    edges: [{ from: 'main.ts', specifier: './numbers.js', to: 'numbers.ts' }],
    mode: 'standard',
  });
  assert.deepEqual(facts.diagnostics, []);
  assert.deepEqual(bundle.blockers, []);
  const js = bundle.outputs.filter(o => o.kind === 'javascript');
  assert.equal(js.length, 2);
  function emitted(path) {
    const output = js.find(o => o.path === 'dist/' + path);
    const data = Buffer.from(output.bytes, 'hex');
    assert.equal(sha256(data), output.digest);
    return data;
  }
  const origin = bundle.origins.find(o => o.source === 'numbers.ts');
  assert.deepEqual(origin.statements.map(({ start, end, status }) =>
    status === 'emitted' && source.slice(start, end)), source.split('\n'));
  assert.deepEqual(origin.exports.map(o => o.names), names.map(name => [name]));
  const dir = mkdtempSync(join(tmpdir(), 'leaner-w08-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const dependency = join(dir, 'numbers.js');
  const main = emitted('main.js'), numbers = emitted('numbers.js');
  writeFileSync(dependency, numbers);
  const code = translateJavaScript(main, ['--module', 'numbers.js=' + dependency]);
  assert.ok(code.includes('-- stdin.js SHA-256: ' + sha256(main)));
  assert.ok(code.includes('-- numbers.js SHA-256: ' + sha256(numbers)));
  return code;
}

test('numeric observations survive actual project emit, JavaScript linking and Lean execution', t => {
  const rows = expressions.map(([id, expr, key]) => ['div_' + id, expr, words[key]]);
  for (const [index, expr, signed, unsigned] of JSON.parse(bytes)) {
    // The cast is erased by the checked TypeScript emit. Both operations
    // on undefined are still present and require JS coercion at runtime.
    const input = expr === 'undefined' ? '(undefined as unknown as number)' : expr;
    rows.push(['signed_' + index, input + ' | 0', word(signed)],
      ['unsigned_' + index, input + ' >>> 0', word(unsigned)]);
  }
  assert.equal(rows.length, 144);
  const source = rows.map(([name, expr]) =>
    'export function ' + name + '(): number { return ' + expr + '; }').join('\n');
  const code = linkProject(t, rows.map(([name]) => name), source);
  const checks = rows.map(([name, , expected]) => [
    '#eval showResult "' + name + '" (Generated.' + name + ' [])',
    'example : result (Generated.' + name + ' []) = some 0x' + expected + ' := by decide +kernel',
  ].join('\n')).join('\n');
  const log = verify(t, code + `
open Leaner.Source.Local
def result (s : Stmt) : Option Nat := do
  let initial ← start s
  let ([.returned (.number x)], .done) := machine.run 12 initial | none
  return x.toBits

def showResult (name : String) (s : Stmt) : IO Unit := do
  let some n := result s | throw (IO.userError name)
  IO.println (name ++ " " ++ toString n)
` + checks);
  if (log === null) return;
  assert.deepEqual(log.trim().split(/\r?\n/),
    rows.map(([name, , bits]) => name + ' ' + BigInt('0x' + bits)));
});

test('all pinned BigInt rows survive project emit, JavaScript linking and Lean execution', t => {
  verifyJavaScript(t, (batch, names) => {
    const source = batch.map(({ op, expr }, i) => {
      const type = /^[<>]/.test(op) ? 'boolean' : 'bigint';
      return `export function ${names[i]}(): ${type} { return ${expr}; }`;
    }).join('\n');
    return linkProject(t, names, source);
  });
});
