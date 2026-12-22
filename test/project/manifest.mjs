// A W07 test oracle for examples/project. All paths come from the reviewed
// fixture or trusted checkout. The input record cannot select files to read.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { posix } from 'node:path';
import { captureProject } from '../../src/project/emit.mjs';
import { encodeRequest, encodeResponse } from '../../src/project/protocol.mjs';
import { compiler, hash, snapshot } from './harness.mjs';
import { reference } from './reference.mjs';

const read = name => readFileSync(new URL('../../' + name, import.meta.url));
const leanHashes = {
  javaScript: '0bbde9aa31ac1b112a003bfe860dfd002713fca68b365d842d075b8dee0dc9c8',
  heap: '443bf039d24992defca6fe452ce3db3232301b678f4b97d46dd4251713a8fd87',
};
const policy = {
  attributes: 'reject', conditions: [], dynamic: 'reject', externalContracts: [],
  goal: 'module', host: 'closedModuleGraph', numbers: 'js',
  resolution: 'relative-explicit-js', sourceMaps: 'advisory',
};

function canonical(value) {
  return Buffer.from(JSON.stringify(value, (_, v) => {
    if (!v || typeof v !== 'object' || Array.isArray(v)) return v;
    return Object.fromEntries(Object.keys(v).sort().map(k => [k, v[k]]));
  }));
}

function frame(family, producer, request, dependencies, payload) {
  const bytes = canonical(payload);
  return {
    family, producer, request, dependencies, payload, major: '1', minor: '0',
    digest: hash(bytes), length: String(bytes.length),
  };
}

// Walk actual source imports, independently of the Rust bundle catalog.
export function imports(code) {
  const order = new Map();
  function visit(text) {
    for (const [, mod] of text.matchAll(/^import (Leaner(?:\.[A-Za-z0-9_]+)+)$/gm)) {
      const path = mod.replaceAll('.', '/') + '.lean';
      if (order.has(path)) continue;
      const bytes = read(path);
      visit(bytes.toString());
      order.set(path, { path, digest: hash(bytes) });
    }
  }
  visit(code);
  return [...order.values()];
}

function writesAndPlan(item, bundle) {
  // A fresh stock host writes all eight files on disk. Use its JS and
  // TypeScript's JS parser for the expected request, independent of Acorn.
  const { outputs, diagnostics, emitSkipped } = reference(item);
  assert.deepEqual(diagnostics, []);
  assert.equal(emitSkipped, false);
  assert.equal(outputs.length, 8);
  const writes = outputs.map(({ path, bytes, sources }) => {
    const kind = path.endsWith('.js') ? 'javascript' : path.endsWith('.js.map') ? 'sourceMap'
      : path.endsWith('.d.ts') ? 'declaration' : 'declarationMap';
    return { path, kind, sources, digest: hash(Buffer.from(bytes, 'hex')) };
  });
  assert.deepEqual(bundle.outputs.map(({ bytes, ...rest }) => rest), writes);
  const entry = 'dist/main.js';
  const { ts } = compiler;
  const js = outputs.find(o => o.path === entry);
  const source = ts.createSourceFile(entry, Buffer.from(js.bytes, 'hex').toString(),
    ts.ScriptTarget.ES2022, false, ts.ScriptKind.JS);
  assert.equal(source.statements.length, 2);
  const [declaration] = source.statements;
  assert.ok(ts.isImportDeclaration(declaration));
  const literal = declaration.moduleSpecifier;
  const resolved = posix.join(posix.dirname(entry), literal.text);
  const requests = [{
    kind: 'import', importer: entry, specifier: literal.text, resolved,
    start: String(literal.getStart(source)), end: String(literal.end),
  }];
  const modules = [entry, resolved].map(path => ({
    path, sha256: writes.find(w => w.kind === 'javascript' && w.path === path).digest,
  }));
  return { writes, plan: { entry, modules, requests, policy, runtimePaths: [] } };
}

export function replayExample(cli) {
  const producer = hash(readFileSync(cli));
  const item = {
    mode: 'standard', roots: ['main.ts'],
    files: Object.fromEntries(['main.ts', 'units.ts'].map(path =>
      [path, read('examples/project/' + path).toString()])),
    probes: [{ path: 'package.json', state: 'missing' }],
    edges: [{ from: 'main.ts', specifier: './units.js', to: 'units.ts' }],
  };
  const wire = snapshot(item, compiler.tools, producer);
  const { payload: inputs, request: snapshotId } = JSON.parse(wire);
  const check = encodeRequest(wire, item.mode);
  const compilerRequest = hash('ProjectCheck/1.0\n' + compiler.tools.adapter + '\n' +
    hash(canonical({ mode: item.mode, snapshot: JSON.parse(wire) })));
  const capture = captureProject(compiler, check);
  assert.equal(capture.request, compilerRequest);
  assert.deepEqual(capture.bundle.blockers, []);
  const [front, emit] = encodeResponse(capture).split('\n').map(s => JSON.parse(s));
  const facts = hash(canonical(front.payload));
  const bundle = hash(canonical(emit.payload));
  assert.deepEqual(emit.dependencies, [snapshotId, facts]);
  const { writes, plan } = writesAndPlan(item, emit.payload);
  const materials = {
    facts, bundle, compilerRequest, writes, snapshot: snapshotId,
    compilerEdges: front.payload.edges, compilerOptions: front.payload.options,
    compilerProbes: front.payload.probes,
    files: inputs.files.map(({ path, kind, digest }) => ({ path, kind, digest })),
    configs: [], probes: item.probes, roots: item.roots, tools: compiler.tools,
  };
  const parser = {
    acorn: hash(read('node_modules/acorn/dist/acorn.js')),
    adapter: hash(Buffer.concat([read('src/javascript/fragments.cjs'), Buffer.from('\n'),
      read('src/javascript.cjs')])),
    edition: '2025', version: '8.15.0',
  };

  return (bytes, target) => {
    const actual = JSON.parse(bytes);
    const { code } = actual.payload.lean;
    assert.equal(hash(code), leanHashes[target], 'reviewed Lean program');
    const lean = {
      code, digest: hash(code), imports: imports(code), toolchain: read('lean-toolchain').toString().trim(),
    };
    const request = {
      compilerRequest, disposition: 'translate', entry: 'main.ts', mode: item.mode,
      namespace: 'Generated', policy: hash(canonical(policy)), profile: inputs.profile, target,
    };
    const id = hash('ProjectTranslationRequest/1.0\n' + producer + '\n' + hash(canonical(request)));
    const loadPlan = frame('LoadPlan', producer, id, [snapshotId, bundle, parser.acorn, parser.adapter], plan);
    const evidence = { certification: 'notRequested', elaboration: 'notRequested', translation: 'generated' };
    const expected = frame('ArtifactManifest', producer, id, [snapshotId, facts, bundle, loadPlan.digest, lean.digest],
      { evidence, lean, loadPlan, materials, origins: emit.payload.origins, parser, request });
    assert.deepEqual(actual, expected);
    assert.ok(bytes.equals(canonical(expected)), 'manifest must use exact canonical bytes');
    return code;
  };
}
