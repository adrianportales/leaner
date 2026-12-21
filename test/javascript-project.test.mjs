// A closed project with a re-export. Use the reviewed tables as data,
// then feed the captured JS bytes directly into the linker and Lean.
import test from 'node:test';
import { run } from './project/harness.mjs';
import assert from 'node:assert/strict';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { sha256 } from './baseline/observe.mjs';
import { expressions, words } from './test262/division.mjs';
import { translateJavaScript, verify } from './support.mjs';

const bytes = readFileSync(new URL('./test262/conversions.json', import.meta.url));
assert.equal(sha256(bytes), '6283bec086e59894fae87317f416d448f57a48d8b644df81d946ba7ea7c07e38');

function word(n) {
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(n);
  return bits.toString('hex');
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
  assert.equal(new Set(rows.map(([name]) => name)).size, rows.length);
  const source = rows.map(([name, expr]) =>
    'export function ' + name + '(): number { return ' + expr + '; }').join('\n');
  const entry = 'export { ' + rows.map(([name]) => name).join(', ') + ' } from "./numbers.js";\n';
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
  const dir = mkdtempSync(join(tmpdir(), 'leaner-w08-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const dependency = join(dir, 'numbers.js');
  writeFileSync(dependency, emitted('numbers.js'));
  const code = translateJavaScript(emitted('main.js'), ['--module', 'numbers.js=' + dependency]);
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
