import assert from 'node:assert/strict';
import test from 'node:test';
import { run } from './project/harness.mjs';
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
