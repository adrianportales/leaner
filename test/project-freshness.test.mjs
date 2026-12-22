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

test('inlined const enums invalidate the entry even when the runtime never loads the dependency', t => {
  const root = mkdtempSync(join(tmpdir(), 'leaner-enum-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const name of ['out', 'dist']) mkdirSync(join(root, name));
  const write = (file, bytes) => writeFileSync(join(root, file), bytes);
  const { roots, edges, files } = cases.find(c => c.name === 'enum-erased');
  const main = 'import { Flag } from "./dep.js";\nexport function selected(): number { return Flag.Alias; }\n';
  write('main.ts', main);
  const entry = 'dist/main.js';

  function project(operation, args = [], expected = 0) {
    const result = spawnSync(cli, ['--json', '--project', operation, 'project.json', '-o', 'out', ...args], {
      cwd: root, encoding: 'utf8', windowsHide: true, timeout: 60_000,
    });
    assert.ifError(result.error);
    assert.equal(result.status, expected, result.stderr || result.stdout);
    if (expected === 0) assert.equal(result.stderr, '');
    else assert.equal(result.stdout, '');
    return JSON.parse(result.stderr || result.stdout);
  }

  function prepare(mode, dep) {
    write('dep.ts', dep);
    write('project.json', JSON.stringify({
      schema: 'LeanerProject/1.0', roots, entry: 'main.ts', mode, edges,
      files: Object.keys(files).map(path => ({ path, kind: 'module' })),
    }));
    const disk = reference({ files: { 'main.ts': main, 'dep.ts': dep }, roots, mode });
    assert.deepEqual(disk.diagnostics, []);
    assert.equal(disk.emitSkipped, false);
    return disk.outputs.map(({ path, bytes }) => ({ path, bytes: Buffer.from(bytes, 'hex') }));
  }

  function publish(writes) {
    const { digest } = project('translate');
    const path = join(root, 'out', digest + '.json');
    const bytes = readFileSync(path);
    assert.equal(hash(bytes), digest);
    const { payload } = JSON.parse(bytes);
    const graph = payload.loadPlan.payload;
    assert.deepEqual(payload.materials.writes.map(w => [w.path, w.digest]),
      writes.map(w => [w.path, hash(w.bytes)]));
    assert.deepEqual(payload.materials.compilerEdges.map(e => e.to), ['dep.ts']);
    const js = writes.find(w => w.path === entry).bytes;
    assert.deepEqual(graph.modules, [{ path: entry, sha256: hash(js) }]);
    assert.deepEqual(graph.requests, []);
    return { digest, bytes, path, js, lean: payload.lean, graph };
  }

  const check = generation => ['--expect', generation.digest, '--deployed', '.'];
  const stale = generation => assert.equal(project('freshness', check(generation), 1)[0].code, 'CLI_STALE');
  const fresh = generation => assert.equal(project('freshness', check(generation)).deployment, 'matched');
  const dep = files['dep.ts'];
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
  const depJS = writes => writes.find(w => w.path === 'dist/dep.js').bytes;
  assert.notDeepEqual(depJS(initial), depJS(preserved));
  assert.deepEqual(third.graph, first.graph);
  assert.deepEqual(third.lean, first.lean);
  write(entry, first.js);
  fresh(third);
  stale(first); // Identical executable bytes, different capture policy.

  const restored = publish(prepare('standard', dep));
  assert.deepEqual(restored.bytes, first.bytes);
  fresh(first);
  stale(third);
  const generations = [first, second, third];
  assert.deepEqual(readdirSync(join(root, 'out')).sort(), generations.map(g => g.digest + '.json').sort());
  for (const g of generations) assert.deepEqual(readFileSync(g.path), g.bytes);

  for (const [generation, bits] of [[first, '0x3ff0000000000000'], [second, '0x4000000000000000']]) {
    verify(t, generation.lean.code + '\nopen Leaner.Source\n' +
      'def selectedBits : Option Nat := do\n' +
      '  let start ← Local.start (Generated.selected [])\n' +
      '  let ([.returned (.number v)], .done) := Local.machine.run 100 start | none\n' +
      '  return v.toBits\n' +
      '#guard selectedBits == some ' + bits + '\n');
  }
});
