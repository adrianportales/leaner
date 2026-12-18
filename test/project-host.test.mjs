import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { decodeSnapshot } from '../src/project/decode.mjs';
import { createProject, loadCompiler } from '../src/project/host.mjs';

const installed = fileURLToPath(new URL('../node_modules/typescript/', import.meta.url));
const sha = data => createHash('sha256').update(data).digest('hex');
const adapter = sha('host unit tests');
const compiler = loadCompiler(installed, adapter);
const { tools } = compiler;

function edge(from, name, to) {
  return { from, specifier: Buffer.from(name, 'utf16le').swap16().toString('hex'), to };
}

function snapshot(sources, overrides = {}) {
  const files = Object.keys(sources).sort().map(path => {
    const bytes = Buffer.from(sources[path]);
    const kind = path.endsWith('.json') ? 'config' : path.endsWith('.d.ts') ? 'declaration' : 'module';
    return { bytes: bytes.toString('hex'), digest: sha(bytes),
      encoding: bytes.toString('hex').startsWith('efbbbf') ? 'utf8-bom' : 'utf8', kind, path };
  });
  const payload = {
    aliases: [], case: 'sensitive', configs: files.filter(f => f.kind === 'config').map(f => f.path),
    edges: [], entry: 'main.ts', environment: [], files, probes: [],
    profile: 'ts5.9.3-strict-es2022-esnext-bundler', roots: ['main.ts'], runtime: [],
    symlinks: 'reject', tools, ...overrides,
  };
  const raw = JSON.stringify(payload);
  const digest = sha(raw);
  return decodeSnapshot(Buffer.from(JSON.stringify({
    dependencies: [tools.adapter, tools.compiler, tools.host, ...tools.libraries.map(lib => lib.digest)],
    digest, family: 'ProjectSnapshot', length: String(raw.length), major: '1', minor: '0',
    payload, producer: adapter, request: sha('ProjectSnapshot/1.0\n' + adapter + '\n' + digest),
  }))).payload;
}

const main = { 'main.ts': '\uFEFFexport const x = "🙃";\r\n' };

test('host loads the exact pinned inputs without Node package resolution or ts.sys', () => {
  assert.equal(compiler.ts.version, '5.9.3');
  assert.equal(compiler.ts.sys, undefined);
  assert.equal(tools.adapter, adapter);
  assert.equal(tools.compiler, sha(readFileSync(join(installed, 'lib/typescript.js'))));
  assert.equal(tools.host, sha(readFileSync(process.execPath)));
  assert.deepEqual(tools.libraries.map(l => l.path), [
    'lib.decorators.d.ts', 'lib.decorators.legacy.d.ts', 'lib.es5.d.ts',
  ]);
  for (const lib of tools.libraries) {
    assert.equal(lib.digest, sha(readFileSync(join(installed, 'lib', lib.path))));
  }
  assert.throws(() => loadCompiler('./node_modules/typescript', adapter), /absolute/);
});

test('changed compiler bytes are rejected before evaluation and changed libraries before use', t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-host-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const lib = join(dir, 'lib');
  mkdirSync(lib);
  writeFileSync(join(dir, 'package.json'), '{"main":"trap.js"}');
  writeFileSync(join(dir, 'trap.js'), 'throw Error("executed package main");');
  const file = join(lib, 'typescript.js');
  writeFileSync(file, 'throw Error("executed unpinned bytes");');
  assert.throws(() => loadCompiler(dir, adapter), /typescript.js.*digest/);
  copyFileSync(join(installed, 'lib/typescript.js'), file);
  for (const { path } of tools.libraries) {
    copyFileSync(join(installed, 'lib', path), join(lib, path));
  }
  assert.equal(loadCompiler(dir, adapter).ts.version, '5.9.3');
  writeFileSync(join(lib, 'lib.es5.d.ts'), 'declare const injected: true;');
  assert.throws(() => loadCompiler(dir, adapter), /lib.es5.d.ts.*digest/);
});

test('only the declared tool inventory can interpret a snapshot', () => {
  const payload = snapshot(main);
  for (const key of ['compiler', 'adapter', 'host', 'libraries']) {
    const changed = { ...tools, [key]: key === 'libraries' ? tools.libraries.slice(1) : sha('other') };
    assert.throws(() => createProject(compiler, { ...payload, tools: changed }, 'standard'), /tools/);
  }
  assert.throws(() => createProject(compiler, payload, 'typo'), /mode/);
  assert.throws(() => createProject(compiler, payload, 'constructor'), /mode/);
});

test('strict profile loads exactly its three libraries and strips one source BOM', () => {
  const { program, options, edges, probes } = createProject(compiler, snapshot(main), 'standard');
  assert.deepEqual(program.getSourceFiles().map(f => f.fileName).sort(), [
    ...tools.libraries.map(l => '/lib/' + l.path), '/project/main.ts',
  ]);
  assert.equal(program.getSourceFile('/project/main.ts').text, main['main.ts'].slice(1));
  assert.deepEqual(program.getGlobalDiagnostics(), []);
  assert.deepEqual(program.getSemanticDiagnostics(), []);
  assert.equal(options.preserveConstEnums, undefined);
  assert.equal(options.noEmitOnError, false);
  assert.deepEqual(options.types, []);
  assert.deepEqual(edges, []);
  assert.deepEqual(probes, [{ path: 'main.ts', state: 'present' }]);
  const writes = [];
  program.emit(undefined, name => writes.push(name));
  assert.deepEqual(writes, ['main.js.map', 'main.js', 'main.d.ts.map', 'main.d.ts']
    .map(name => '/project/dist/' + name));
  assert.throws(() => program.emit(), /write/);
});

test('the resolver records repeated, type-only, re-export and cyclic edges in callback order', () => {
  const name = '../dep.js';
  const sources = {
    'src/main.ts': "import type { T } from '../dep.js'; export { x } from '../dep.js'; export type U = T;",
    'dep.ts': "import './src/main.js'; export const x=42; export type T=string;",
  };
  const expected = [edge('src/main.ts', name, 'dep.ts'), edge('src/main.ts', name, 'dep.ts'),
    edge('dep.ts', './src/main.js', 'src/main.ts')];
  const overrides = { entry: 'src/main.ts', roots: ['src/main.ts'], edges: expected };
  const { edges, program } = createProject(compiler, snapshot(sources, overrides), 'standard');
  assert.deepEqual(edges.map(({ from, specifier, to }) => ({ from, specifier, to })), expected);
  assert.deepEqual(edges.map(e => [e.kind, e.typeOnly]), [
    ['import', true], ['export', false], ['import', false],
  ]);
  assert.deepEqual(edges[0].probes, [{ path: 'dep.ts', state: 'present' }]);
  assert.deepEqual(program.getSemanticDiagnostics(), []);
  for (const stale of [expected.slice(1), expected.toReversed()]) {
    assert.throws(() => createProject(compiler,
      snapshot(sources, { ...overrides, edges: stale }), 'standard'), /edges/);
  }
});

test('declaration lookups record checked misses without inventing a W05 module edge', () => {
  const sources = {
    'main.ts': "export type T = import('./dep.js').T;",
    'dep.d.ts': 'export type T = boolean;',
  };
  const probes = ['dep.ts', 'dep.tsx'].map(path => ({ path, state: 'missing' }));
  assert.throws(() => createProject(compiler, snapshot(sources), 'standard'), /undeclared.*dep.ts/);
  const { edges, program } = createProject(compiler, snapshot(sources, { probes }), 'standard');
  assert.equal(edges[0].to, 'dep.d.ts');
  assert.equal(edges[0].typeOnly, true);
  assert.deepEqual(edges[0].probes, [...probes, { path: 'dep.d.ts', state: 'present' }]);
  assert.deepEqual(program.getSemanticDiagnostics(), []);
});

test('a fully declared missing side-effect import remains an unresolved compiler edge', () => {
  const sources = { 'main.ts': "import './missing.js';" };
  const probes = ['ts', 'tsx', 'd.ts', 'js', 'jsx', 'js.ts', 'js.tsx', 'js.d.ts', 'js.js', 'js.jsx']
    .map(ext => 'missing.' + ext).sort().map(path => ({ path, state: 'missing' }));
  const { edges } = createProject(compiler, snapshot(sources, { probes }), 'standard');
  assert.equal(edges[0].to, null);
  assert.deepEqual([...new Set(edges[0].probes.map(p => p.path))].sort(), probes.map(p => p.path));
  const absent = snapshot({ 'main.ts': "import './absent/dep.js';" },
    { probes: [{ path: 'absent', state: 'missing' }] });
  const nested = createProject(compiler, absent, 'standard').edges[0];
  assert.equal(nested.to, null);
  assert.deepEqual(nested.probes[0], absent.probes[0]);
  assert.throws(() => createProject(compiler,
    snapshot(sources, { probes: probes.slice(1) }), 'standard'), /undeclared/);
});

test('compiler policy prevents silently ignored roots and traversal back into the project', () => {
  for (const path of ['main.js', 'node_modules/main.ts']) {
    const payload = snapshot({ [path]: 'export {};' }, { entry: path, roots: [path] });
    assert.throws(() => createProject(compiler, payload, 'standard'), /root/);
  }
  const escaped = snapshot({ 'main.ts': "import '../project/dep.js';", 'dep.ts': 'export {};' },
    { edges: [edge('main.ts', '../project/dep.js', 'dep.ts')] });
  assert.throws(() => createProject(compiler, escaped, 'standard'), /outside project/);
});

test('undeclared paths and unsupported ambient or resolution mechanisms are policy errors', () => {
  for (const source of [
    "import './undeclared.js';", "import '../outside.js';", "import '/project/dep.js';",
    "import './node_modules/dep.js';", "import 'fs';", "import './dep';",
    '/// <reference types="node" />\nexport {};',
    '/// <reference path="./dep.ts" />\nexport {};',
    '/// <reference lib="dom" />\nexport {};',
    '/// <reference no-default-lib="true" />\nexport {};',
  ]) {
    const payload = snapshot({ 'main.ts': source, 'dep.ts': 'export {};' });
    assert.throws(() => createProject(compiler, payload, 'standard'), /Project policy/, source);
  }
  for (const overrides of [
    { aliases: [{ path: 'alias.ts', target: 'main.ts' }] },
    { environment: [{ name: 'NODE_OPTIONS', value: '0020' }] },
  ]) {
    assert.throws(() => createProject(compiler, snapshot(main, overrides), 'standard'), /Project policy/);
  }
});

test('only explicit files and equivalent options are accepted in a single JSONC config', () => {
  const config = text => snapshot({ ...main, 'tsconfig.json': text });
  const input = config('{\n// explicit list\n"files":["./main.ts"],' +
    '"compilerOptions":{"strict":true,"target":"es2022","lib":["es5"],"outDir":"dist",},}');
  const { program, configDiagnostics } = createProject(compiler, input, 'standard');
  assert.deepEqual(configDiagnostics, []);
  assert.deepEqual(program.getRootFileNames(), ['/project/main.ts']);
  for (const bad of [
    '{"files":["other.ts"]}', '{"include":["*.ts"]}', '{"files":["main.ts"],"extends":"./base"}',
    '{"files":["main.ts"],"compilerOptions":{"strict":false}}',
    '{"files":["main.ts"],"compilerOptions":{"plugins":[]}}',
    '{"files":["main.ts"],"compilerOptions":{"target":"es2015","target":"es2022"}}',
    '{"files":["main.ts"],"compilerOptions":{"strict":1}}', '{"files":["main.ts"]',
  ]) {
    assert.throws(() => createProject(compiler, config(bad), 'standard'), /config/, bad);
  }
});
