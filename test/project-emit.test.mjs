import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { cases } from './project/cases.mjs';
import { reference } from './project/reference.mjs';
import { captureProject, projectCompiler } from '../src/project/emit.mjs';
import { encodeRequest, encodeResponse } from '../src/project/protocol.mjs';

const compiler = projectCompiler(fileURLToPath(new URL('../node_modules/typescript', import.meta.url)));
const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const units = text => Buffer.from(text, 'utf16le').swap16().toString('hex');

// Independent W05 writer for the on-disk reference inputs. The Rust tests
// independently drive the actual snapshot producer through the worker.
function snapshot({ files, roots, edges }, tools = compiler.tools) {
  const payload = {
    aliases: [], case: 'sensitive', configs: [],
    edges: edges.map(e => ({ from: e.from, specifier: units(e.specifier), to: e.to })),
    entry: roots[0], environment: [],
    files: Object.keys(files).sort().map(path => ({
      bytes: Buffer.from(files[path]).toString('hex'), digest: hash(files[path]),
      encoding: files[path].startsWith('\ufeff') ? 'utf8-bom' : 'utf8', kind: 'module', path,
    })),
    probes: [], profile: 'ts5.9.3-strict-es2022-esnext-bundler', roots, runtime: [], symlinks: 'reject', tools,
  };
  const bytes = JSON.stringify(payload);
  const digest = hash(bytes);
  const producer = hash('W06 test');
  return Buffer.from(JSON.stringify({
    dependencies: [tools.adapter, tools.compiler, tools.host, ...tools.libraries.map(l => l.digest)],
    digest, family: 'ProjectSnapshot', length: String(bytes.length), major: '1', minor: '0',
    payload, producer, request: hash('ProjectSnapshot/1.0\n' + producer + '\n' + digest),
  }));
}

function run(item) {
  const wire = snapshot(item);
  const request = encodeRequest(wire, item.mode);
  const capture = captureProject(compiler, request);
  const frames = encodeResponse(capture).split('\n').map(line => JSON.parse(line));
  assert.deepEqual(frames.map(f => f.family), ['FrontendFacts', 'EmitBundle']);
  for (const frame of frames) {
    const bytes = JSON.stringify(frame.payload);
    assert.equal(frame.digest, hash(bytes));
    assert.equal(frame.length, String(Buffer.byteLength(bytes)));
    assert.equal(frame.request, JSON.parse(request).request);
  }
  assert.equal(frames[1].dependencies[1], frames[0].digest);
  return capture;
}

test('sealed project writes, file order, maps and diagnostics agree with clean TypeScript programs', () => {
  const runs = new Map();
  for (const item of cases) {
    const expected = reference(item);
    const result = run(item);
    const { facts, bundle } = result;
    const outputs = bundle.outputs.map(({ digest, kind, ...output }) => {
      assert.equal(hash(Buffer.from(output.bytes, 'hex')), digest);
      return output;
    });
    assert.deepEqual({ outputs, diagnostics: facts.diagnostics, emitSkipped: bundle.emitSkipped }, expected, item.name);
    assert.equal(facts.files.length, Object.keys(item.files).length);
    assert.equal(facts.edges.length, item.edges.length);
    assert.equal(bundle.origins.length, outputs.filter(o => o.path.endsWith('.js')).length);
    const allowed = !['invalid', 'denied', 'unchecked', 'declarations', 'noEmit'].includes(item.name);
    assert.equal(bundle.blockers.length === 0, allowed, item.name);
    runs.set(item.name, result);
  }
  assert.equal(runs.size, 12);
  assert.equal(new Set([...runs.values()].map(r => r.request)).size, runs.size);
  assert.deepEqual(runs.get('unchecked').bundle.blockers, ['unchecked']);
  assert.deepEqual(runs.get('invalid').bundle.blockers, ['diagnostics']);
  assert.deepEqual(runs.get('noEmit').bundle.blockers, ['no-executable']);
  assert.deepEqual(runs.get('declarations').bundle.blockers, ['no-executable']);
  assert.ok(runs.get('denied').bundle.blockers.includes('skipped'));
  const enumOrigin = name => runs.get(name).bundle.origins.find(o => o.source === 'dep.ts');
  assert.equal(enumOrigin('enum-erased').statements[0].status, 'erased');
  assert.equal(enumOrigin('enum-preserved').statements[0].status, 'emitted');
  assert.deepEqual(enumOrigin('enum-preserved').statements[0].forms, ['VariableStatement', 'ExpressionStatement']);
  assert.deepEqual(enumOrigin('enum-preserved').exports[0].names, ['Flag']);
  assert.deepEqual(run(cases[0]), runs.get('strict'));
});

test('literal star exports stay distinct from export-all declarations', () => {
  const item = cases.find(c => c.name === 'relative');
  const result = run({ ...item, files: {
    ...item.files, 'main.ts': 'const x = 1; export { x as "*" }; export * from "./dep.js";',
  } });
  const main = result.bundle.origins.find(o => o.source === 'main.ts');
  assert.deepEqual(main.exports.map(e => [e.star, e.names]), [[false, ['*']], [true, []]]);
});

test('a declaration error retains partial JS writes without admitting the project', () => {
  const item = { ...cases[0], files: { 'main.ts': 'export const a = new class { private x = 1; };' } };
  const { bundle, facts } = run(item);
  assert.ok(facts.diagnostics.some(d => d.phase === 'declaration' && d.code === 4094));
  assert.deepEqual(bundle.outputs.map(o => o.path), ['dist/main.js.map', 'dist/main.js']);
  assert.deepEqual(bundle.missing, ['dist/main.d.ts', 'dist/main.d.ts.map']);
  assert.deepEqual(bundle.blockers, ['diagnostics', 'skipped', 'incomplete']);
});

test('an emitted helper colliding with a project binding blocks admission despite a clean source check', () => {
  const item = { ...cases[0], files: {
    'main.ts': 'declare function deco(...args:any[]): any; const __esDecorate = 1; @deco export class C {}',
  } };
  const { bundle, facts } = run(item);
  assert.deepEqual(facts.diagnostics, []);
  assert.deepEqual(bundle.blockers, ['helper-collision']);
  const [helper] = bundle.origins[0].helpers;
  assert.equal(helper.binding, '__esDecorate');
  assert.equal(helper.collision, true);
  assert.match(helper.digest, /^[a-f0-9]{64}$/);
  assert.deepEqual(bundle.outputs.map(o => o.bytes), reference(item).outputs.map(o => o.bytes));
});

test('compiler helpers and suppressed checks are retained without running the output', () => {
  const item = { ...cases[0], files: {
    'main.ts': '// @ts-nocheck\nusing resource = openResource();\nexport const mark = 1;\n',
  } };
  const { bundle, facts } = run(item);
  assert.ok(bundle.blockers.includes('unchecked'));
  assert.ok(facts.gaps.some(g => g.kind === '@ts-nocheck'));
  assert.deepEqual(bundle.origins[0].helpers.map(h => h.name).sort(),
    ['typescript:addDisposableResource', 'typescript:disposeResources']);
  assert.equal(bundle.compiler, compiler.tools.compiler);
});

test('a mismatched snapshot, stale tool identity or altered request is refused', () => {
  const item = cases.find(c => c.name === 'relative');
  const capture = wire => captureProject(compiler, encodeRequest(wire, 'standard'));
  assert.throws(() => capture(snapshot({ ...item, edges: [] })));
  assert.throws(() => capture(snapshot(item, { ...compiler.tools, compiler: 'a'.repeat(64) })));
  const request = encodeRequest(snapshot(item), 'standard');
  assert.throws(() => captureProject(compiler, request.replace('"standard"', '"preserve"')));
  assert.throws(() => captureProject(compiler, request + '\n'));
  assert.throws(() => captureProject(compiler, request.slice(0, -1)));
  assert.throws(() => captureProject(compiler, request.replace('"major":"1"', '"major":"1","major":"1"')));
});
