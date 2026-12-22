import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { cli, verify } from './support.mjs';
import { cases } from './project/cases.mjs';
import { hash } from './project/harness.mjs';
import { reference } from './project/reference.mjs';

function fixture(t, { roots, edges }, flags = []) {
  const root = mkdtempSync(join(tmpdir(), 'leaner-freshness-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const name of ['out', 'dist']) mkdirSync(join(root, name));
  const write = (file, bytes) => writeFileSync(join(root, file), bytes);

  function project(operation, args = [], expected = 0) {
    const output = operation === 'inventory' ? [] : ['-o', 'out', ...flags];
    const result = spawnSync(cli, ['--json', '--project', operation, 'project.json', ...output, ...args], {
      cwd: root, encoding: 'utf8', windowsHide: true, timeout: 60_000,
    });
    assert.ifError(result.error);
    assert.equal(result.status, expected, result.stderr || result.stdout);
    if (expected === 0 || operation === 'inventory') assert.equal(result.stderr, '');
    else assert.equal(result.stdout, '');
    return JSON.parse(result.stderr || result.stdout);
  }

  function prepare(files, mode = 'standard') {
    for (const [name, text] of Object.entries(files)) write(name, text);
    write('project.json', JSON.stringify({
      schema: 'LeanerProject/1.0', roots, entry: 'main.ts', mode, edges,
      files: Object.keys(files).map(path => ({ path, kind: 'module' })),
    }));
    const disk = reference({ files, roots, mode });
    assert.deepEqual(disk.diagnostics, []);
    assert.equal(disk.emitSkipped, false);
    const writes = Object.fromEntries(disk.outputs.map(w => [w.path, Buffer.from(w.bytes, 'hex')]));
    assert.equal(Object.keys(writes).length, disk.outputs.length);
    return writes;
  }

  function publish(writes) {
    const { digest, status } = project('translate');
    assert.equal(status, 'published');
    const path = join(root, 'out', digest + '.json');
    const bytes = readFileSync(path);
    assert.equal(hash(bytes), digest);
    const { payload } = JSON.parse(bytes);
    const graph = payload.loadPlan.payload;
    assert.deepEqual(payload.materials.writes.map(w => [w.path, w.digest]),
      Object.entries(writes).map(([name, data]) => [name, hash(data)]));
    assert.deepEqual(payload.materials.compilerEdges.map(e => e.to), edges.map(e => e.to));
    assert.equal(hash(payload.lean.code), payload.lean.digest);
    return { digest, bytes, path, lean: payload.lean, graph };
  }

  function unchanged(generations) {
    assert.deepEqual(readdirSync(join(root, 'out')).sort(), generations.map(g => g.digest + '.json').sort());
    for (const g of generations) assert.deepEqual(readFileSync(g.path), g.bytes);
  }

  const check = generation => ['--expect', generation.digest, '--deployed', '.'];
  function stale(generation) {
    const [error] = project('freshness', check(generation), 1);
    assert.equal(error.code, 'CLI_STALE');
    return error.message;
  }
  function fresh(generation) {
    assert.deepEqual(project('freshness', check(generation)), {
      schema: 'ProjectReceipt/1.0', digest: generation.digest, status: 'fresh', deployment: 'matched',
    });
  }
  return { write, project, prepare, publish, unchanged, fresh, stale };
}

test('inlined const enums invalidate the entry even when the runtime never loads the dependency', t => {
  const item = cases.find(c => c.name === 'enum-erased');
  const directory = fixture(t, item);
  const { write, fresh, stale } = directory;
  const main = 'import { Flag } from "./dep.js";\nexport function selected(): number { return Flag.Alias; }\n';
  const entry = 'dist/main.js';
  const prepare = (mode, dep) => directory.prepare({ 'main.ts': main, 'dep.ts': dep }, mode);
  function publish(writes) {
    const generation = directory.publish(writes);
    const js = writes[entry];
    assert.deepEqual(generation.graph.modules, [{ path: entry, sha256: hash(js) }]);
    assert.deepEqual(generation.graph.requests, []);
    return { ...generation, js };
  }

  const dep = item.files['dep.ts'];
  const initial = prepare('standard', dep);
  const first = publish(initial);
  // Deploy only the executable entry. A corrupt standalone map is advisory.
  write(entry, first.js);
  write(entry + '.map', Buffer.from([0xff]));
  fresh(first);

  const secondWrites = prepare('standard', dep.replace('One = 1', 'One = 2'));
  stale(first);
  const second = publish(secondWrites);
  assert.notEqual(first.digest, second.digest);
  assert.notDeepEqual(first.js, second.js);
  assert.notEqual(first.lean.digest, second.lean.digest);
  stale(second); // New source, old deployment.
  write(entry, second.js);
  fresh(second);

  const preserved = prepare('preserve', dep);
  const third = publish(preserved);
  assert.notEqual(first.digest, third.digest);
  assert.notDeepEqual(initial['dist/dep.js'], preserved['dist/dep.js']);
  assert.deepEqual(third.graph, first.graph);
  assert.deepEqual(third.lean, first.lean);
  write(entry, first.js);
  fresh(third);
  stale(first); // Identical executable bytes, different capture policy.

  const restored = publish(prepare('standard', dep));
  assert.deepEqual(restored.bytes, first.bytes);
  fresh(first);
  stale(third);
  directory.unchanged([first, second, third]);

  for (const [generation, bits] of [[first, '0x3ff0000000000000'], [second, '0x4000000000000000']]) {
    verify(t, generation.lean.code + '\nopen Leaner.Source\n' +
      'def selectedBits : Option Nat := do\n' +
      '  let start ← Local.start (Generated.selected [])\n' +
      '  let ([.returned (.number v)], .done) := Local.machine.run 100 start | none\n' +
      '  return v.toBits\n' +
      '#guard selectedBits == some ' + bits + '\n');
  }
});

test('a changed implementation behind a re-export invalidates both source and deployment checks', t => {
  const spec = {
    roots: ['main.ts'],
    edges: [
      { from: 'main.ts', specifier: './bridge.js', to: 'bridge.ts' },
      { from: 'bridge.ts', specifier: './leaf.js', to: 'leaf.ts' },
    ],
  };
  const { prepare, publish, write, project, fresh, stale, unchanged } = fixture(t, spec, ['--heap']);
  const leaf = 'export function f(x: number): number { return x * 2; }\n';
  const files = body => ({
    'main.ts': 'import { scale } from "./bridge.js";\nexport function convert(x: number) { return scale(x); }\n',
    'bridge.ts': 'export { f as scale } from "./leaf.js";\n',
    'leaf.ts': body,
  });
  const original = prepare(files(leaf));
  const paths = ['dist/main.js', 'dist/bridge.js', 'dist/leaf.js'];
  assert.equal(Object.keys(original).length, 12);
  function changes(other) {
    assert.deepEqual(Object.keys(other), Object.keys(original));
    return Object.keys(original).filter(path => !original[path].equals(other[path]));
  }
  const first = publish(original);
  assert.deepEqual(first.graph.requests.map(r => [r.kind, r.importer, r.resolved]), [
    ['import', paths[0], paths[1]], ['reexport', paths[1], paths[2]],
  ]);
  const modules = writes => paths.map(path => ({ path, sha256: hash(writes[path]) }));
  assert.deepEqual(first.graph.modules, modules(original));
  for (const path of paths) write(path, original[path]);
  fresh(first);

  // The stock compiler reproduces all three declarations and both importers.
  const changed = prepare(files(leaf.replace('* 2', '* 3')));
  assert.deepEqual(changes(changed), ['dist/leaf.js']);
  stale(first); // The deployed bytes still match the first generation.
  const second = publish(changed);
  assert.notEqual(first.digest, second.digest);
  assert.notEqual(first.lean.digest, second.lean.digest);
  assert.deepEqual(second.graph.modules, modules(changed));
  assert.match(stale(second), /dist\/leaf\.js/);
  write('dist/leaf.js', changed['dist/leaf.js']);
  fresh(second);

  // An erased assertion changes source evidence while restoring the original JS.
  const annotated = prepare(files(leaf.replace('x * 2', 'x * 2 as number')));
  assert.deepEqual(changes(annotated), ['dist/leaf.js.map', 'dist/leaf.d.ts.map']);
  write('dist/leaf.js', original['dist/leaf.js']);
  stale(first);
  const third = publish(annotated);
  assert.notEqual(first.digest, third.digest);
  assert.deepEqual(third.graph, first.graph);
  assert.deepEqual(third.lean, first.lean);
  fresh(third);

  // Inventory reports the writes after TS2322. Translation must leave
  // every complete publication untouched.
  const broken = leaf.replace('x * 2', 'false');
  const stock = reference({ files: files(broken), roots: spec.roots, mode: 'standard' });
  assert.deepEqual(stock.diagnostics.map(d => [d.file, d.code]), [['leaf.ts', 2322]]);
  assert.equal(stock.emitSkipped, false);
  write('leaf.ts', broken);
  const inventory = project('inventory', [], 1);
  assert.equal(inventory.status, 'blocked');
  assert.equal(inventory.compiler.emitSkipped, false);
  assert.equal(stock.outputs.length, 12);
  assert.deepEqual(inventory.compiler.diagnostics.map(d => [d.file, Number(d.code)]), [['leaf.ts', 2322]]);
  assert.deepEqual(inventory.compiler.writes.map(w => [w.path, w.digest]),
    stock.outputs.map(w => [w.path, hash(Buffer.from(w.bytes, 'hex'))]));
  assert.equal(project('translate', [], 1)[0].code, 'JS_PROJECT');
  unchanged([first, second, third]);

  write('leaf.ts', leaf);
  assert.deepEqual(publish(original).bytes, first.bytes);
  fresh(first);
  stale(third);
  unchanged([first, second, third]);
  const cold = fixture(t, spec, ['--heap']);
  assert.deepEqual(cold.publish(cold.prepare(files(leaf))).bytes, first.bytes);

  for (const [generation, bits] of [[first, '0x4010000000000000'], [second, '0x4018000000000000']]) {
    verify(t, generation.lean.code + '\nopen Leaner.Source\n' +
      'def converted : Option Nat := do\n' +
      '  let args := [Value.number (.ofBits 0x4000000000000000)]\n' +
      '  let .returned (.prim (.number x)) := Heap.observe 500 (Generated.convert args) | none\n' +
      '  return x.toBits\n' +
      '#guard converted == some ' + bits + '\n');
  }
});
