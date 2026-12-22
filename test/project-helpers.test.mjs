import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { cli, verify } from './support.mjs';
import { hash, run } from './project/harness.mjs';
import { reference } from './project/reference.mjs';

const decorated = 'function deco(...args: any[]): void {} @deco export class C {}';
const plain = 'export function invert(x: unknown) { return !x; }';
const declaration = 'node_modules/tslib/index.d.ts';
const metadata = 'node_modules/tslib/package.json';

function fixture(source) {
  return {
    files: {
      'main.ts': source,
      'package.json': '{"type":"module"}',
      [metadata]: JSON.stringify({ name: 'tslib', version: '0.0.0', type: 'module',
        exports: { '.': { types: './index.d.ts', import: './runtime.js' } } }),
      [declaration]: 'export declare function __esDecorate(...args: any[]): void;\n' +
        'export declare function __runInitializers(...args: any[]): any;\n',
    },
    kinds: { 'package.json': 'package', [metadata]: 'package', [declaration]: 'declaration' },
    edges: [], roots: ['main.ts'], mode: 'importHelpers',
  };
}

test('a synthetic tslib resolution need not generate a runtime import', () => {
  for (const source of [plain, decorated]) {
    const item = fixture(source);
    const { facts, bundle } = run(item);
    assert.equal(facts.options.importHelpers, true);
    assert.deepEqual(facts.diagnostics, []);
    assert.deepEqual(bundle.blockers, []);
    assert.equal(facts.edges.length, 1);
    const [edge] = facts.edges;
    assert.equal(edge.kind, 'helper');
    assert.equal(edge.from, 'main.ts');
    assert.equal(edge.to, declaration);
    assert.equal(edge.specifier, '00740073006c00690062');
    assert.ok(edge.probes.some(p => p.path === metadata && p.state === 'present'));
    const disk = reference(item);
    assert.deepEqual(disk.diagnostics, []);
    assert.equal(disk.emitSkipped, false);
    assert.deepEqual(bundle.outputs.map(({ path, bytes, sources }) => ({ path, bytes, sources })), disk.outputs);
    const js = Buffer.from(disk.outputs.find(w => w.path === 'dist/main.js').bytes, 'hex').toString();
    const bindings = bundle.origins[0].helpers.map(h => h.binding);
    if (source === decorated) {
      assert.match(js, /^import \{ __esDecorate, __runInitializers \} from "tslib";/);
      assert.deepEqual(bindings, ['__esDecorate', '__runInitializers']);
    } else {
      assert.doesNotMatch(js, /tslib/);
      assert.deepEqual(bindings, []);
    }
  }
});

test('user-written bare imports and undeclared helper lookups remain outside the profile', () => {
  const authored = fixture('import { __esDecorate } from "tslib"; export { __esDecorate };');
  assert.throws(() => run(authored), /local relative/);
  const absent = fixture(decorated);
  delete absent.files[declaration];
  assert.throws(() => run(absent), /undeclared lookup/);
  const mislabeled = fixture(decorated);
  mislabeled.kinds[metadata] = 'module';
  assert.throws(() => run(mislabeled), /package/);
});

// Run only these fixed, local fixtures. The helper bodies exercise loading
// and module initialization. They do not model the published tslib package.
function helperDirectory(t) {
  const root = mkdtempSync(join(tmpdir(), 'leaner-helpers-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  for (const name of ['dist', 'node_modules/tslib', 'out']) mkdirSync(join(root, name), { recursive: true });
  const write = (path, content) => writeFileSync(join(root, path), content);

  function project(operation, args = [], expected = 0) {
    const flags = operation === 'inventory' ? [] : ['--heap', '-o', 'out'];
    const result = spawnSync(cli, ['--json', '--project', operation, 'project.json', ...flags, ...args], {
      cwd: root, encoding: 'utf8', timeout: 60_000, windowsHide: true,
    });
    assert.ifError(result.error);
    assert.equal(result.status, expected, result.stderr || result.stdout.slice(0, 1000));
    if (result.stderr) assert.equal(result.stdout, '');
    return JSON.parse(result.stderr || result.stdout);
  }

  function observeNode(observed) {
    const node = spawnSync(process.execPath, ['--input-type=module', '-e',
      'try { const mod = await import("./dist/main.js"); console.log("return", String(mod.mark())) }' +
      ' catch (e) { if (e instanceof SyntaxError) console.log("SyntaxError");' +
      ' else if (typeof e === "bigint") console.log("throw", String(e)); else throw e; }'],
    { cwd: root, encoding: 'utf8', timeout: 30_000, windowsHide: true });
    assert.ifError(node.error);
    assert.equal(node.status, 0, node.stderr);
    assert.equal(node.stdout.trim(), observed);
  }

  return { root, write, project, observeNode };
}

test('changing just the captured helper changes initialization in Node and the linked Lean heap', t => {
  const { root, write, project, observeNode } = helperDirectory(t);
  const item = fixture(decorated + '\nexport function mark() { return 7n; }\n');
  const runtime = 'node_modules/tslib/runtime.js';
  const legacy = 'node_modules/tslib/legacy.cjs';
  const pkg = JSON.parse(item.files[metadata]);
  pkg.exports['.'].require = './legacy.cjs';
  item.files[metadata] = JSON.stringify(pkg);
  for (const [path, bytes] of Object.entries(item.files)) write(path, bytes);
  write('project.json', JSON.stringify({
    schema: 'LeanerProject/1.0', entry: 'main.ts', mode: item.mode, roots: item.roots,
    files: Object.keys(item.files).map(path => ({ path, kind: item.kinds[path] ?? 'module' })),
    probes: [runtime, legacy].map(path => ({ path, kind: 'module' })),
  }));
  const disk = reference(item);
  assert.deepEqual(disk.diagnostics, []);
  const emitted = Buffer.from(disk.outputs.find(o => o.path === 'dist/main.js').bytes, 'hex');
  write('dist/main.js', emitted);

  const blocked = project('inventory', [], 1);
  assert.equal(blocked.status, 'blocked');
  assert.equal(blocked.loadPlan.requests[0].specifier, 'tslib');
  assert.equal(blocked.loadPlan.requests[0].resolved, null);
  assert.ok(blocked.loadPlan.blockers.some(d => d.message.includes(runtime)));
  let previous;
  for (const [body, observed, wanted] of [
    ['return 0;', 'return 7', '.returned (.prim (.bigint 7))'],
    ['throw 11n;', 'throw 11', '.threw (.prim (.bigint 11)) none'],
  ]) {
    const helper = 'export function __esDecorate() {} export function __runInitializers() { ' + body + ' }';
    write(runtime, helper);
    const { digest } = project('translate');
    const path = join(root, 'out', digest + '.json');
    const bytes = readFileSync(path);
    assert.equal(digest, hash(bytes));
    const { payload } = JSON.parse(bytes);
    const graph = payload.loadPlan.payload;
    assert.deepEqual(graph.modules, [
      { path: 'dist/main.js', sha256: hash(emitted) }, { path: runtime, sha256: hash(helper) },
    ]);
    assert.equal(graph.policy.helper.digest, hash(item.files[metadata]));
    const check = ['--expect', digest, '--deployed', '.'];
    assert.equal(project('freshness', check).deployment, 'matched');
    if (previous) {
      assert.notEqual(previous.digest, digest);
      assert.equal(project('freshness', previous.check, 1)[0].code, 'CLI_STALE');
      assert.deepEqual(readFileSync(previous.path), previous.bytes);
    }
    previous = { check, digest, path, bytes };

    observeNode(observed);
    verify(t, payload.lean.code + '\nopen Leaner.Source Leaner.Source.Heap\n' +
      '#guard observe 8000 (Generated.mark []) == ' + wanted + '\n');
  }
  const { check, path, bytes } = previous;
  // The selected runtime and metadata are still byte-identical. A closer
  // package or a package self-reference can change the actual code loaded.
  const shadow = 'dist/node_modules/tslib';
  const substitute = 'export function __esDecorate() {} export function __runInitializers() { throw 19n; }';
  mkdirSync(join(root, shadow), { recursive: true });
  write(shadow + '/package.json', item.files[metadata]);
  write(shadow + '/runtime.js', substitute);
  observeNode('throw 19');
  assert.equal(project('freshness', ['--expect', previous.digest]).status, 'fresh');
  assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
  rmSync(join(root, shadow), { recursive: true });
  write('dist/substitute.js', substitute);
  write('dist/package.json', JSON.stringify({ name: 'tslib', type: 'module', exports: './substitute.js' }));
  observeNode('throw 19');
  assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
  rmSync(join(root, 'dist/package.json'));
  observeNode('throw 11');
  assert.equal(project('freshness', check).deployment, 'matched');
  assert.deepEqual(readFileSync(path), bytes);

  write(metadata, item.files[metadata].replace('"import"', '"default"'));
  assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
  write(metadata, item.files[metadata]);
  write(legacy, 'throw new Error("inactive condition");');
  assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
  assert.deepEqual(readFileSync(path), bytes);
});

test('a nested package can change the module format of a leaf with no helper import', t => {
  const { root, write, project, observeNode } = helperDirectory(t);
  const item = fixture(decorated + '\nexport { mark } from "./nested/leaf.js";\n');
  item.files['nested/leaf.ts'] = 'export function mark() { return 7n; }\n';
  item.edges.push({ from: 'main.ts', specifier: './nested/leaf.js', to: 'nested/leaf.ts' });
  item.probes = ['nested/node_modules', 'nested/package.json'].map(path => ({ path, state: 'missing' }));
  const { facts, bundle } = run(item);
  assert.deepEqual(facts.diagnostics, []);
  assert.deepEqual(bundle.blockers, []);
  const runtime = 'node_modules/tslib/runtime.js';
  item.files[runtime] = 'export function __esDecorate() {} export function __runInitializers() { return 0; }';
  mkdirSync(join(root, 'nested'));
  mkdirSync(join(root, 'dist/nested'));
  for (const [path, bytes] of Object.entries(item.files)) write(path, bytes);
  for (const output of bundle.outputs.filter(o => o.path.endsWith('.js'))) {
    write(output.path, Buffer.from(output.bytes, 'hex'));
  }
  write('project.json', JSON.stringify({
    schema: 'LeanerProject/1.0', entry: 'main.ts', mode: item.mode, roots: item.roots, edges: item.edges,
    files: Object.keys(item.files).map(path => ({ path, kind: item.kinds[path] ?? 'module' })),
    probes: item.probes.map(({ path }) => ({ path, kind: 'package' })),
  }));

  const { digest } = project('translate');
  const check = ['--expect', digest, '--deployed', '.'];
  // A helper search never starts at this leaf. Only its package scope matters.
  mkdirSync(join(root, 'dist/nested/node_modules/tslib'), { recursive: true });
  observeNode('return 7');
  assert.equal(project('freshness', check).deployment, 'matched');
  write('dist/nested/package.json', '{"type":"commonjs"}');
  observeNode('SyntaxError');
  assert.equal(project('freshness', ['--expect', digest]).status, 'fresh');
  assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
  rmSync(join(root, 'dist/nested/package.json'));
  observeNode('return 7');
  assert.equal(project('freshness', check).deployment, 'matched');
  const bytes = readFileSync(join(root, 'out', digest + '.json'));
  assert.equal(hash(bytes), digest);
  assert.deepEqual(JSON.parse(bytes).payload.loadPlan.payload.policy.helper.absent,
    ['dist/nested/package.json', 'dist/node_modules/tslib', 'dist/package.json']);
});

test('reordering import and default changes the loaded helper with identical TypeScript output', t => {
  const { root, write, project, observeNode } = helperDirectory(t);
  const item = fixture(decorated + '\nexport function mark() { return 7n; }\n');
  const runtime = 'node_modules/tslib/runtime.js';
  const fallback = 'node_modules/tslib/fallback.js';
  const helper = body => 'export function __esDecorate() {} export function __runInitializers() { ' + body + ' }';
  const implementations = { [runtime]: helper('return 0;'), [fallback]: helper('throw 29n;') };
  const order = branches => JSON.stringify({ name: 'tslib', version: '0.0.0', type: 'module',
    exports: { '.': { types: './index.d.ts', require: './legacy.cjs', ...branches } } });
  const importFirst = order({ import: './runtime.js', default: './fallback.js' });
  const defaultFirst = order({ default: './fallback.js', import: './runtime.js' });
  for (const [path, bytes] of Object.entries({ ...item.files, ...implementations })) write(path, bytes);
  write('project.json', JSON.stringify({
    schema: 'LeanerProject/1.0', entry: 'main.ts', mode: item.mode, roots: item.roots,
    files: Object.keys(item.files).map(path => ({ path, kind: item.kinds[path] ?? 'module' })),
    probes: [runtime, fallback].map(path => ({ path, kind: 'module' })),
  }));

  let original;
  for (const [config, condition, target, observed, wanted] of [
    [importFirst, 'import', runtime, 'return 7', '.returned (.prim (.bigint 7))'],
    [defaultFirst, 'default', fallback, 'throw 29', '.threw (.prim (.bigint 29)) none'],
  ]) {
    item.files[metadata] = config;
    write(metadata, config);
    const disk = reference(item);
    assert.deepEqual(disk.diagnostics, []);
    if (original) assert.deepEqual(disk.outputs, original.outputs);
    const js = Buffer.from(disk.outputs.find(o => o.path === 'dist/main.js').bytes, 'hex');
    write('dist/main.js', js);
    observeNode(observed);

    const { digest } = project('translate');
    // Deploy only the selected helper entry.
    const served = 'served-' + condition;
    mkdirSync(join(root, served, 'dist'), { recursive: true });
    mkdirSync(join(root, served, 'node_modules/tslib'), { recursive: true });
    write(served + '/package.json', item.files['package.json']);
    write(served + '/dist/main.js', js);
    write(served + '/' + metadata, config);
    write(served + '/' + target, implementations[target]);
    const check = ['--expect', digest, '--deployed', served];
    const bytes = readFileSync(join(root, 'out', digest + '.json'));
    assert.equal(hash(bytes), digest);
    const { payload } = JSON.parse(bytes);
    const plan = payload.loadPlan.payload;
    assert.equal(payload.materials.compilerEdges[0].to, declaration);
    assert.equal(plan.policy.helper.condition, condition);
    assert.equal(plan.policy.helper.digest, hash(config));
    assert.equal(plan.policy.helper.target, target);
    assert.equal(plan.requests[0].resolved, target);
    assert.deepEqual(plan.modules, [
      { path: 'dist/main.js', sha256: hash(js) }, { path: target, sha256: hash(implementations[target]) },
    ]);
    assert.equal(project('freshness', check).deployment, 'matched');
    write(served + '/' + metadata, config === importFirst ? defaultFirst : importFirst);
    assert.equal(project('freshness', check, 1)[0].code, 'CLI_STALE');
    write(served + '/' + metadata, config);
    verify(t, payload.lean.code + '\nopen Leaner.Source Leaner.Source.Heap\n' +
      '#guard observe 8000 (Generated.mark []) == ' + wanted + '\n');
    if (!original) original = { digest, check, bytes, outputs: disk.outputs };
    else {
      assert.notEqual(digest, original.digest);
      assert.equal(project('freshness', original.check, 1)[0].code, 'CLI_STALE');
    }
  }

  // A missing selected file never causes a retry of the next condition.
  write(metadata, importFirst);
  rmSync(join(root, runtime));
  const missing = project('inventory', [], 1);
  assert.equal(missing.loadPlan.helper.target, runtime);
  assert.equal(missing.loadPlan.requests[0].resolved, null);
  assert.ok(missing.loadPlan.blockers.some(d => d.message.includes(runtime)));
  write(runtime, implementations[runtime]);
  observeNode('return 7');
  assert.equal(project('freshness', original.check).deployment, 'matched');
  const path = join(root, 'out', original.digest + '.json');
  assert.deepEqual(readFileSync(path), original.bytes);
});
