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
