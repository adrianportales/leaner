import assert from 'node:assert/strict';
import test from 'node:test';
import ts from 'typescript';
import { collectFacts } from '../src/project/facts.mjs';

// A small, in-memory compiler host keeps the collector tests independent of
// project acquisition and the reference invocation. Never execute the output.
const library = [
  '/// <reference no-default-lib="true"/>',
  'interface Array<T> { length: number }',
  'interface Object {} interface String {} interface Number {}',
  'interface Function {} interface CallableFunction {} interface NewableFunction {}',
  'interface Boolean {} interface RegExp {} interface IArguments {}',
  'declare function parseInt(s: string): number;',
].join('\n');

function capture(sources, options = {}, config = []) {
  const files = new Map(Object.entries(sources).map(([name, text]) => ['/project/' + name, text]));
  const roots = [...files.keys()];
  files.set('/lib/lib.es5.d.ts', library);
  const host = {
    getCurrentDirectory: () => '/project',
    getCanonicalFileName: name => name,
    getDefaultLibFileName: () => '/lib/lib.es5.d.ts',
    getNewLine: () => '\n',
    useCaseSensitiveFileNames: () => true,
    fileExists: name => files.has(name),
    readFile: name => files.get(name),
    writeFile() {},
    getSourceFile(name, target) {
      if (files.has(name)) return ts.createSourceFile(name, files.get(name), target, true);
    },
  };
  const program = ts.createProgram(roots, {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler, strict: true,
    types: [], ...options,
  }, host);
  const result = program.emit();
  const facts = collectFacts(ts, program, config, result.diagnostics);
  assert.deepEqual(JSON.parse(JSON.stringify(facts)), facts);
  return facts;
}

test('diagnostics keep phase, dependency identity, UTF-16 spans and emit duplicates', () => {
  const prefix = 'const mark = "🚀"; export const ';
  const source = '// first\r\n' + prefix + 'bad: number = true;';
  const { diagnostics, gaps } = capture({
    'root.ts': "export {bad} from './dep.js';",
    'dep.ts': source,
  }, { noEmitOnError: true });
  assert.deepEqual(gaps, []);
  assert.deepEqual(diagnostics, ['semantic', 'emit'].map(phase => ({
    phase, category: 'Error', code: 2322, file: 'dep.ts', start: source.indexOf('bad'),
    length: 3, line: 2, column: prefix.length + 1,
    message: "Type 'boolean' is not assignable to type 'number'.",
  })));
});

test('chains and related locations survive, global errors have no invented file', () => {
  const { diagnostics } = capture({
    'error.ts': [
      'type Needs = { inner: { value: boolean } };',
      'declare const actual: { inner: { value: number } };',
      'const result: Needs = actual;',
      'const missing: Needs = {};',
    ].join('\n'),
  }, { noLib: true }, [{ category: ts.DiagnosticCategory.Warning, code: 1, messageText: 'config' }]);
  assert.deepEqual(diagnostics[0], { category: 'Warning', code: 1, message: 'config', phase: 'config' });
  const global = diagnostics.find(d => d.phase === 'global');
  assert.equal(global.code, 2318);
  assert.equal('file' in global || 'start' in global, false);
  const assignment = diagnostics.find(d => d.code === 2322);
  assert.match(assignment.message, /Type 'number' is not assignable/);
  assert.equal(assignment.chain.code, 2322);
  assert.equal(assignment.chain.next[0].next[0].category, 'Error');
  const missing = diagnostics.find(d => d.code === 2741);
  assert.equal(missing.related[0].file, 'error.ts');
  assert.equal(missing.related[0].line, 1);
});

test('disabled checks and library exemptions stay visible, per-file pragmas follow the parser', () => {
  const { files, gaps } = capture({
    'a.ts': '// @TS-NOCHECK\nconst x: string = false;',
    'b.ts': '// @ts-nocheck\n// @ts-check\nexport {};',
    'c.js': 'const y = 1;',
    'd.d.ts': 'declare const z: number;',
  }, { noCheck: true, skipLibCheck: true, allowJs: true, noEmit: true });
  assert.deepEqual(gaps.map(g => [g.kind, g.file]), [
    ['noCheck', undefined], ['skipLibCheck', '/lib/lib.es5.d.ts'],
    ['@ts-nocheck', 'a.ts'], ['uncheckedJs', 'c.js'], ['skipLibCheck', 'd.d.ts'],
  ]);
  assert.deepEqual(files.find(f => f.file === 'b.ts').pragmas.map(p => p.kind),
    ['@ts-nocheck', '@ts-check']);
  assert.equal(files.find(f => f.file === 'd.d.ts').declaration, true);
  assert.equal(files.some(f => f.file.startsWith('/lib/')), false);
  assert.equal(capture({ 'a.ts': '' }, { skipDefaultLibCheck: true }).gaps[0].kind, 'skipDefaultLibCheck');
});

test('the parser distinguishes real suppression comments from JSX, regex and template text', () => {
  const prefix = 'const x = `🚀${ ';
  const source = [
    'const a = "// @ts-ignore"; const r = /[// @ts-ignore]/;',
    'const jsx = <div>// @ts-ignore</div>;',
    'const t = `outer ${1} // @ts-expect-error`;',
    prefix + '// @ts-ignore',
    'missing }`;',
    '/* multiline\u2028 * @ts-expect-error */',
    'const bad: string = false;',
  ].join('\n');
  const { gaps } = capture({ 'index.tsx': source }, { jsx: ts.JsxEmit.Preserve });
  assert.deepEqual(gaps.map(g => [g.kind, g.line, g.column]), [
    ['@ts-ignore', 4, prefix.length + 1], ['@ts-expect-error', 7, 1],
  ]);
  assert.equal(gaps[0].start, source.lastIndexOf('// @ts-ignore'));
});

test('stable declaration links distinguish aliases, merged and shadowed names, and shorthand reads', () => {
  const sources = {
    'root.ts': [
      "import { fn as first } from './dep.js';",
      "export { fn as second, type Item } from './dep.js';",
      'const x = parseInt("1");',
      'function nested(x: number, parseInt: string) { return { x, parseInt }; }',
      'export const value = first(x);',
    ].join('\n'),
    'dep.ts': [
      'export interface Item { a: number }',
      'export interface Item { b: number }',
      'export function fn(x: number) { return x; }',
    ].join('\n'),
  };
  const facts = capture(sources);
  assert.deepEqual(facts, capture(sources));
  assert.deepEqual(facts.diagnostics, []);
  const { files, symbols } = facts;
  const root = files.find(f => f.file === 'root.ts');
  const dependency = files.find(f => f.file === 'dep.ts');
  assert.equal(root.goal, 'module');
  const bindings = new Map(symbols.map(s => [s.id, s]));
  assert.equal(bindings.size, symbols.length);
  const names = text => root.nodes.filter(n => n.kind === 'Identifier' && n.text === text);
  const [outer, inner, shorthand, use] = names('x');
  assert.notEqual(inner.symbol, outer.symbol);
  assert.notEqual(inner.scope, outer.scope);
  assert.equal(shorthand.symbol, inner.symbol);
  assert.notEqual(shorthand.property, shorthand.symbol);
  assert.equal(use.symbol, outer.symbol);
  const [builtin, local, returned] = names('parseInt');
  assert.equal(bindings.get(builtin.symbol).declarations[0].file, '/lib/lib.es5.d.ts');
  assert.notEqual(local.symbol, builtin.symbol);
  assert.equal(returned.symbol, local.symbol);
  const first = bindings.get(names('first')[0].symbol);
  const second = root.exports.find(e => e.name === 'second');
  assert.deepEqual(second.spaces, ['value']);
  assert.equal(bindings.get(second.symbol).alias, first.alias);
  assert.equal(bindings.get(first.alias).declarations[0].file, 'dep.ts');
  const item = root.exports.find(e => e.name === 'Item');
  assert.deepEqual(item.spaces, ['type']);
  const merged = bindings.get(bindings.get(item.symbol).alias);
  assert.deepEqual(merged.declarations, dependency.nodes.filter(n => n.kind === 'InterfaceDeclaration')
    .map(n => ({ file: 'dep.ts', node: n.id })));
  for (const file of files) {
    const byId = new Map(file.nodes.map(n => [n.id, n]));
    assert.equal(byId.size, file.nodes.length);
    for (const n of file.nodes) {
      if (n.symbol) assert.ok(bindings.has(n.symbol));
      const starts = n.children.map(id => byId.get(id).start);
      assert.deepEqual(starts, starts.toSorted((a, b) => a - b));
    }
  }
});

test('advisory signatures, narrowing and enum constants retain source distinctions', () => {
  const { diagnostics, files } = capture({
    'main.ts': [
      "import { E } from './flag.js';",
      'function f(x: number): number;',
      'function f(x: string): string;',
      'function f(x: string | number) { return x; }',
      'function g(x: string | number) { if (typeof x === "string") return f(x); }',
      'const z = E.Zero, s = E.Text;',
      'const escaped = { ["\\ud800"]: 0, \\u0061: 1 };',
      'const lambda: (x: number) => number = p => p;',
    ].join('\n'),
    'flag.ts': 'export const enum E { Zero = -0, Text = "str" }',
  });
  assert.deepEqual(diagnostics, []);
  const { nodes } = files.find(f => f.file === 'main.ts');
  const call = nodes.find(n => n.kind === 'CallExpression');
  const declarations = nodes.filter(n => n.kind === 'FunctionDeclaration');
  assert.deepEqual(call.advisory.signature.declaration, { file: 'main.ts', node: declarations[1].id });
  assert.equal(nodes.find(n => n.id === call.children.at(-1)).advisory.type, 'string');
  assert.equal(nodes.find(n => n.kind === 'ArrowFunction').advisory.contextualType, '(x: number) => number');
  const constants = nodes.filter(n => n.kind === 'PropertyAccessExpression').map(n => n.advisory.constant);
  assert.deepEqual(constants, [{ binary64: '8000000000000000' }, { string: 'str' }]);
  assert.equal(nodes.find(n => n.raw === '"\\ud800"').text, '\ud800');
  assert.equal(nodes.find(n => n.raw === '\\u0061').text, 'a');
});

test('missing and omitted syntax remain visible and excessive syntax depth fails closed', () => {
  const { files, diagnostics } = capture({ 'bad.ts': 'const a = [,]; const b = ;' });
  assert.ok(diagnostics.some(d => d.phase === 'syntactic'));
  assert.equal(files[0].goal, 'script');
  assert.ok(files[0].nodes.some(n => n.missing));
  assert.ok(files[0].nodes.some(n => n.kind === 'OmittedExpression'));
  assert.throws(() => capture({ 'deep.ts': '!'.repeat(270) + 'false;' }), /syntax depth/i);
});
test('option and declaration errors remain distinct from emit and unresolved aliases', () => {
  const invalid = capture({ 'main.ts': 'export const c = 1;' }, { declarationMap: true });
  assert.deepEqual(invalid.diagnostics.map(d => [d.phase, d.code]), [['options', 5069]]);
  const inaccessible = capture({
    'main.ts': 'export const c = class { private x = 1 };',
  }, { declaration: true });
  assert.deepEqual(inaccessible.diagnostics.map(d => [d.phase, d.code]),
    [['declaration', 4094], ['emit', 4094]]);
  const unresolved = capture({ 'main.ts': "export { missing } from './missing.js';" });
  assert.equal(unresolved.diagnostics[0].code, 2307);
  assert.equal(unresolved.symbols[0].unresolvedAlias, true);
  assert.deepEqual(unresolved.symbols[0].spaces, []);
});
