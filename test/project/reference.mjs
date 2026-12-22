// Independent on-disk TypeScript oracle for the trusted local W06 fixtures.
// Never load a project adapter, execute emitted code or update expectations here.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join, normalize, relative, sep } from 'node:path';
import { fileURLToPath } from 'node:url';

const lib = fileURLToPath(new URL('../../node_modules/typescript/lib/', import.meta.url));
const digests = {
  'typescript.js': '3ae902c92cc44dace175c0e69e13a4b0899f6983c6121d76b9ab8dd5795e7675',
  'lib.es5.d.ts': 'c430d44666289dae81f30fa7b2edebf186ecc91a2d4c71266ea6ae76388792e1',
  'lib.decorators.d.ts': '8e7f8264d0fb4c5339605a15daadb037bf238c10b654bb3eee14208f860a32ea',
  'lib.decorators.legacy.d.ts': '782dec38049b92d4e85c1585fbea5474a219c6984a35b004963b00beb1aab538',
};
const libraries = Object.keys(digests).filter(name => name.endsWith('.d.ts'));

for (const [file, digest] of Object.entries(digests)) {
  assert.equal(createHash('sha256').update(readFileSync(join(lib, file))).digest('hex'), digest, file);
}

const { default: ts } = await import('../../node_modules/typescript/lib/typescript.js');
assert.equal(ts.version, '5.9.3');

const modes = {
  standard: {},
  preserve: { preserveConstEnums: true },
  deny: { noEmitOnError: true },
  noEmit: { noEmit: true },
  declarations: { emitDeclarationOnly: true },
  unchecked: { noCheck: true },
  bom: { emitBOM: true },
  verbatim: { verbatimModuleSyntax: true },
  importHelpers: { importHelpers: true },
};

export function reference({ files, roots, mode }) {
  assert.ok(Object.hasOwn(modes, mode));
  for (const name of roots) assert.ok(Object.hasOwn(files, name));
  const root = mkdtempSync(join(tmpdir(), 'leaner-w06-'));
  const path = name => relative(root, name).split(sep).join('/');
  try {
    for (const [name, source] of Object.entries(files)) {
      assert.match(name, /^(?:[A-Za-z0-9_-]+\.ts|package\.json|node_modules\/tslib\/(?:index\.d\.ts|package\.json))$/);
      mkdirSync(dirname(join(root, name)), { recursive: true });
      writeFileSync(join(root, name), source);
    }
    const options = {
      target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
      moduleResolution: ts.ModuleResolutionKind.Bundler,
      strict: true, lib: ['lib.es5.d.ts'], types: [], newLine: ts.NewLineKind.LineFeed,
      rootDir: root, outDir: join(root, 'dist'),
      sourceMap: true, declaration: true, declarationMap: true, noEmitOnError: false,
      ...modes[mode],
    };
    const host = ts.createCompilerHost(options);
    const program = ts.createProgram(roots.map(name => join(root, name)), options, host);
    assert.deepEqual(program.getSourceFiles().map(f => normalize(f.fileName)).sort(), [
      ...libraries.map(name => join(lib, name)),
      ...Object.keys(files).filter(name => name.endsWith('.ts')).map(name => join(root, name)),
    ].sort());

    const diagnostics = [];
    function collect(phase, entries) {
      for (const d of entries) {
        const item = { phase, category: ts.DiagnosticCategory[d.category], code: d.code };
        if (d.file) {
          const { line, character } = d.file.getLineAndCharacterOfPosition(d.start);
          Object.assign(item, {
            file: path(d.file.fileName), start: d.start, length: d.length,
            line: line + 1, column: character + 1,
          });
        }
        // Fail loudly if a new case needs richer diagnostics.
        assert.equal(typeof d.messageText, 'string');
        assert.equal(d.relatedInformation, undefined);
        diagnostics.push({ ...item, message: d.messageText });
      }
    }
    collect('config', program.getConfigFileParsingDiagnostics());
    collect('options', program.getOptionsDiagnostics());
    collect('syntactic', program.getSyntacticDiagnostics());
    collect('global', program.getGlobalDiagnostics());
    collect('semantic', program.getSemanticDiagnostics());
    collect('declaration', program.getDeclarationDiagnostics());

    const outputs = [];
    const result = program.emit(undefined, (file, text, bom, onError, sources) => {
      assert.equal(dirname(normalize(file)), options.outDir);
      host.writeFile(file, text, bom, onError, sources);
      outputs.push({
        path: path(file), bytes: readFileSync(file).toString('hex'),
        sources: sources.map(source => path(source.fileName)),
      });
    });
    collect('emit', result.diagnostics);
    return { outputs, diagnostics, emitSkipped: result.emitSkipped };
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}
