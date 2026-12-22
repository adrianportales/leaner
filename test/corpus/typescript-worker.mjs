// Restricted compile-only worker. No cache path, emitted program, plugin,
// compiler option or module name is supplied by a virtual source.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { pinnedUnit } from './typescript-baselines.mjs';

const hash = data => createHash('sha256').update(data).digest('hex');
const identify = (path, bytes) => ({ path, bytes: Buffer.byteLength(bytes), sha256: hash(bytes) });
const probes = {
  'preserveConstEnums.ts': 'const enum Letter { A = 1, B = 1 }\n',
  'constEnumErrors.ts': 'const bad = missing;\n',
  'constEnums.ts': 'const enum Count { A = 3 }\nfunction lookup(n: number): number { if (n === Count.A) return 1; }\n',
};
const stage = process.argv[2];
assert.ok(['reference', 'stock', 'project'].includes(stage));
const input = JSON.parse(readFileSync(0, 'utf8'));
const files = input ?? probes;
assert.deepEqual(Object.keys(files), Object.keys(probes));
if (input !== null) {
  for (const [path, text] of Object.entries(files)) assert.ok(pinnedUnit(path.slice(0, -3), text));
}

// Check the installed compiler before importing it. This is the release
// built from the same Git revision as the three source/baseline pairs.
const pins = {
  'package.json': '822ef7ca6452205657b6288b066481ecf508bfbf43455d715cf7d3ec457561e6',
  'lib/typescript.js': '3ae902c92cc44dace175c0e69e13a4b0899f6983c6121d76b9ab8dd5795e7675',
  'lib/lib.es5.d.ts': 'c430d44666289dae81f30fa7b2edebf186ecc91a2d4c71266ea6ae76388792e1',
  'lib/lib.decorators.d.ts': '8e7f8264d0fb4c5339605a15daadb037bf238c10b654bb3eee14208f860a32ea',
  'lib/lib.decorators.legacy.d.ts': '782dec38049b92d4e85c1585fbea5474a219c6984a35b004963b00beb1aab538',
};
const installed = new Map();
for (const [path, expected] of Object.entries(pins)) {
  const bytes = readFileSync(new URL('../../node_modules/typescript/' + path, import.meta.url));
  assert.equal(hash(bytes), expected);
  if (path !== 'lib/typescript.js') installed.set('/' + path, bytes.toString());
}
const { version, gitHead } = JSON.parse(installed.get('/package.json'));
assert.equal(version, '5.9.3');
assert.equal(gitHead, 'c63de15a992d37f0d6cec03ac7631872838602cb');
const tools = { version, gitHead, pins, node: process.version, nodeSha256: hash(readFileSync(process.execPath)) };
const project = stage === 'project' ? await import('../project/harness.mjs') : null;
const ts = project ? null : (await import('../../node_modules/typescript/lib/typescript.js')).default;

function compiler(path, mode, relaxNullChecks = false) {
  const baseline = stage === 'reference';
  const root = '/project/';
  const sources = new Map([...installed].filter(([file]) => file.endsWith('.d.ts')));
  sources.set(root + path, files[path]);
  const options = baseline ? {
    // The verified harness uses ES5 for these script defaults, CRLF emit,
    // and one directive at most. No library is read from the corpus.
    target: ts.ScriptTarget.ES5, noResolve: false, newLine: ts.NewLineKind.CarriageReturnLineFeed,
    noErrorTruncation: true, skipDefaultLibCheck: true, types: [], lib: ['lib.es5.d.ts'],
  } : {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler, strict: true, types: [], lib: ['lib.es5.d.ts'],
    newLine: ts.NewLineKind.LineFeed, sourceMap: true, declaration: true, declarationMap: true,
    rootDir: '/project', outDir: '/project/dist', noEmitOnError: mode === 'deny',
  };
  if (mode === 'preserve') options.preserveConstEnums = true;
  if (relaxNullChecks) options.strictNullChecks = false;
  const writes = [];
  const host = {
    getCurrentDirectory: () => '/project', useCaseSensitiveFileNames: () => true,
    getCanonicalFileName: name => name, getDefaultLibFileName: () => '/lib/lib.es5.d.ts',
    getNewLine: () => baseline ? '\r\n' : '\n', resolveLibrary: () => ({ resolvedModule: undefined }),
    fileExists: file => sources.has(file), readFile: file => sources.get(file),
    getSourceFile(file, target) {
      assert.ok(sources.has(file));
      return ts.createSourceFile(file, sources.get(file), target, true);
    },
    writeFile(file, text, bom, onError, inputs) {
      assert.ok(file.startsWith(root));
      assert.deepEqual(inputs.map(s => s.fileName), [root + path]);
      writes.push(identify(file.slice(root.length), (bom ? '\ufeff' : '') + text));
    },
  };
  const program = ts.createProgram([root + path], options, host);
  assert.deepEqual(program.getSourceFiles().map(f => f.fileName).sort(), [...sources.keys()].sort());
  const diagnostics = [];
  const messages = [];
  function add(phase, entries) {
    for (const d of entries) {
      // The three reviewed seeds use flat errors with no related locations.
      assert.equal(d.file?.fileName, root + path);
      assert.equal(typeof d.messageText, 'string');
      assert.equal(d.relatedInformation, undefined);
      const { line, character } = d.file.getLineAndCharacterOfPosition(d.start);
      const { code, start, length, messageText: message } = d;
      diagnostics.push({ phase, file: path, category: ts.DiagnosticCategory[d.category], code, start, length,
        line: line + 1, column: character + 1, messageSha256: hash(message) });
      messages.push({ row: line + 1, col: character + 1, code, message, start, length });
    }
  }
  add('config', program.getConfigFileParsingDiagnostics());
  add('options', program.getOptionsDiagnostics());
  add('syntactic', program.getSyntacticDiagnostics());
  add('global', program.getGlobalDiagnostics());
  add('semantic', program.getSemanticDiagnostics());
  if (options.declaration) add('declaration', program.getDeclarationDiagnostics());
  const emit = program.emit();
  add('emit', emit.diagnostics);
  const row = { mode, unit: identify(path, files[path]), options, diagnostics, writes, emitSkipped: emit.emitSkipped };
  if (baseline) {
    row.errors = { sha256: hash(JSON.stringify(messages)), spans: messages.map(({ message, ...rest }) => rest) };
  }
  return row;
}

function capture(path, mode) {
  const item = { files: { [path]: files[path] }, roots: [path], edges: [], mode };
  const { snapshot, request, producer, facts, bundle } = project.run(item);
  const input = JSON.parse(project.snapshot(item));
  assert.equal(snapshot, input.request);
  const digest = hash(JSON.stringify({ mode, snapshot: input }));
  assert.equal(request, hash('ProjectCheck/1.0\n' + producer + '\n' + digest));
  const writes = bundle.outputs.map(w => {
    assert.deepEqual(w.sources, [path]);
    const identity = identify(w.path, Buffer.from(w.bytes, 'hex'));
    assert.equal(identity.sha256, w.digest);
    return identity;
  });
  return {
    mode, unit: identify(path, files[path]), snapshot, request, producer, options: facts.options,
    writes, emitSkipped: bundle.emitSkipped, blockers: bundle.blockers,
    diagnostics: facts.diagnostics.map(({ message, ...d }) => ({ ...d, messageSha256: hash(message) })),
  };
}

const rows = Object.keys(files).flatMap(path => {
  const modes = path === 'preserveConstEnums.ts' ? ['preserve', 'standard']
    : path === 'constEnumErrors.ts' ? ['standard', 'deny'] : ['standard'];
  return (stage === 'reference' ? modes.slice(0, 1) : modes)
    .map(mode => project ? capture(path, mode) : compiler(path, mode));
});
// A stock-only trial, outside the five project comparisons. Vary just
// strictNullChecks to isolate the strict profile's extra return diagnostic.
const nullCheckControl = stage === 'stock' ? compiler('constEnums.ts', 'standard', true) : undefined;
process.stdout.write(JSON.stringify({ stage, synthetic: input === null, tools, rows, nullCheckControl }) + '\n');
