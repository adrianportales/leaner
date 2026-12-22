// Sealed W06 project host. Inputs are the immutable W05 decoder result and
// one trusted TypeScript installation. No path from W05 reaches Node's fs.
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { isAbsolute, join, posix } from 'node:path';
import { compileFunction } from 'node:vm';

const root = '/project';
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const units = text => Buffer.from(text, 'utf16le').swap16().toString('hex');
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

function check(ok, reason) {
  if (!ok) throw new Error('Project policy: ' + reason);
}

// TypeScript 5.9.3 from the locked npm package. es5 references both
// decorators libraries. Keep the library inventory in W05 path order.
const compilerHash = '3ae902c92cc44dace175c0e69e13a4b0899f6983c6121d76b9ab8dd5795e7675';
const libraryHashes = {
  'lib.decorators.d.ts': '8e7f8264d0fb4c5339605a15daadb037bf238c10b654bb3eee14208f860a32ea',
  'lib.decorators.legacy.d.ts': '782dec38049b92d4e85c1585fbea5474a219c6984a35b004963b00beb1aab538',
  'lib.es5.d.ts': 'c430d44666289dae81f30fa7b2edebf186ecc91a2d4c71266ea6ae76388792e1',
};

export function loadCompiler(packageDir, adapterDigest) {
  check(isAbsolute(packageDir), 'expected absolute TypeScript installation path');
  check(/^[0-9a-f]{64}$/.test(adapterDigest), 'adapter digest');
  function pinned(path, expected) {
    const bytes = readFileSync(join(packageDir, 'lib', path));
    check(sha(bytes) === expected, path + ' digest mismatch');
    return bytes.toString('utf8');
  }
  const code = pinned('typescript.js', compilerHash);
  const libraries = new Map();
  for (const [path, digest] of Object.entries(libraryHashes)) {
    libraries.set('/lib/' + path, pinned(path, digest));
  }
  // Evaluate precisely the verified compiler bytes. Do not follow a package
  // entry point or reread the script via require. Shadow the Node bindings to
  // select TypeScript's host-only path, without initializing its disk system.
  const module = { exports: {} };
  compileFunction(code, ['module', 'require', 'process'])(module);
  const ts = module.exports;
  check(ts.version === '5.9.3' && !ts.sys, 'expected host-only TypeScript 5.9.3');
  const tools = {
    adapter: adapterDigest, compiler: compilerHash, host: sha(readFileSync(process.execPath)),
    libraries: Object.entries(libraryHashes).map(([path, digest]) => ({ digest, path })),
  };
  return { ts, tools, libraries };
}

function compilerOptions(ts, mode) {
  const overrides = {
    importHelpers: { importHelpers: true },
    standard: {}, preserve: { preserveConstEnums: true }, deny: { noEmitOnError: true },
    noEmit: { noEmit: true }, declarations: { emitDeclarationOnly: true },
    unchecked: { noCheck: true }, bom: { emitBOM: true }, verbatim: { verbatimModuleSyntax: true },
  };
  check(Object.hasOwn(overrides, mode), 'unsupported invocation mode');
  return {
    target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler, strict: true,
    lib: ['lib.es5.d.ts'], types: [], newLine: ts.NewLineKind.LineFeed,
    rootDir: root, outDir: root + '/dist', sourceMap: true, declaration: true,
    declarationMap: true, noEmitOnError: false, ...overrides[mode],
  };
}

// A config may restate the fixed profile with an explicit files list. Check
// the syntax before handing it to TS so inheritance, plugins, duplicate keys
// and root discovery cannot silently change which project is being checked.
function checkConfig(ts, text, options, rootNames) {
  const path = root + '/tsconfig.json';
  const source = ts.parseJsonText(path, text);
  check(!source.parseDiagnostics.length && source.statements.length === 1, 'config syntax');
  function fields(object, allowed) {
    check(object && ts.isObjectLiteralExpression(object), 'config object');
    const result = new Map();
    for (const prop of object.properties) {
      check(ts.isPropertyAssignment(prop) && ts.isStringLiteral(prop.name), 'config key');
      const key = prop.name.text;
      check(allowed.includes(key) && !result.has(key), 'unsupported or duplicate config key');
      result.set(key, prop.initializer);
    }
    return result;
  }
  const config = fields(source.statements[0].expression, ['files', 'compilerOptions']);
  check(config.has('files') && ts.isArrayLiteralExpression(config.get('files')), 'config files');
  const explicit = config.has('compilerOptions')
    ? fields(config.get('compilerOptions'), Object.keys(options)) : new Map();
  function deny() { throw new Error('Project policy: config discovery'); }
  const host = { useCaseSensitiveFileNames: true, fileExists: deny, readFile: deny, readDirectory: deny };
  const parsed = ts.parseJsonSourceFileConfigFileContent(source, host, root, {}, path);
  check(!parsed.errors.length && same(parsed.fileNames, rootNames) &&
    config.get('files').elements.length === rootNames.length, 'config options or roots');
  for (const key of explicit.keys()) {
    check(same(parsed.options[key], options[key]), 'config option differs from profile: ' + key);
  }
  return parsed.errors;
}

function projectPath(name) {
  check(name.startsWith(root + '/') && posix.normalize(name) === name, 'path outside project');
  return name.slice(root.length + 1);
}

function requestKind(ts, literal) {
  const parent = literal.parent;
  if (ts.isImportDeclaration(parent)) {
    return { kind: 'import', typeOnly: !!parent.importClause?.isTypeOnly };
  }
  if (ts.isExportDeclaration(parent)) return { kind: 'export', typeOnly: parent.isTypeOnly };
  if (ts.isLiteralTypeNode(parent) && ts.isImportTypeNode(parent.parent)) {
    return { kind: 'type', typeOnly: true };
  }
  check(ts.isCallExpression(parent) && parent.expression.kind === ts.SyntaxKind.ImportKeyword,
    'unsupported import form');
  return { kind: 'dynamic', typeOnly: false };
}

/** @param {import('./decode.mjs').ProjectSnapshot} payload */
export function createProject({ ts, tools, libraries }, payload, mode) {
  check(same(tools, payload.tools), 'snapshot tools differ from pinned installation');
  check(!payload.aliases.length && !payload.environment.length, 'unsupported aliases or environment');
  check(!payload.configs.length || same(payload.configs, ['tsconfig.json']), 'unsupported config chain');
  const options = compilerOptions(ts, mode);
  const files = new Map(payload.files.map(file => [file.path, file]));
  const missing = new Set(payload.probes.filter(p => p.state === 'missing').map(p => p.path));
  const probes = [];
  const edges = [];
  function lookup(name) {
    const path = projectPath(name);
    const file = files.get(path);
    check(file || missing.has(path), 'undeclared lookup: ' + path);
    probes.push({ path, state: file ? 'present' : 'missing' });
    return file;
  }
  function readFile(name) {
    if (libraries.has(name)) return libraries.get(name);
    const file = lookup(name);
    if (file) {
      const bytes = Buffer.from(file.bytes, 'hex');
      return bytes.toString('utf8', file.encoding === 'utf8-bom' ? 3 : 0);
    }
  }
  const host = {
    getCurrentDirectory: () => root, getCanonicalFileName: name => name,
    useCaseSensitiveFileNames: () => true, getNewLine: () => '\n',
    getDefaultLibFileName: () => '/lib/lib.es5.d.ts',
    // Disable TS's optional @typescript/lib-* package substitution.
    resolveLibrary: () => ({ resolvedModule: undefined }),
    writeFile() { throw new Error('Project policy: uncaptured write'); },
    readFile,
    fileExists: name => libraries.has(name) || !!lookup(name),
    directoryExists(name) {
      if (name === root || name === '/lib') return true;
      // A recorded missing path cannot contain an index or package.json.
      // Otherwise keep probing exact file names, never infer their absence.
      const path = projectPath(name);
      if (!missing.has(path) && !files.has(path)) return true;
      lookup(name);
      return false;
    },
    getSourceFile(name, target) {
      const text = readFile(name);
      if (text === undefined) return;
      const source = ts.createSourceFile(name, text, target, true);
      if (!libraries.has(name)) {
        const file = files.get(projectPath(name));
        check(source.isDeclarationFile ? file.kind === 'declaration' && name.endsWith('.d.ts')
          : file.kind === 'module' && name.endsWith('.ts'), 'unsupported source kind');
        check(!source.referencedFiles.length && !source.typeReferenceDirectives.length &&
          !source.libReferenceDirectives.length && !source.hasNoDefaultLib, 'unsupported reference directive');
      }
      return source;
    },
    resolveModuleNameLiterals(literals, containingFile, redirect, opts, source) {
      const from = projectPath(containingFile);
      return literals.map(literal => {
        const spec = literal.text;
        // TS 5.9.3 asks about a synthetic "tslib" import even when the
        // final output needs no helpers. Source-written bare requests
        // remain outside this profile, including a literal "tslib".
        const helper = opts.importHelpers && spec === 'tslib' &&
          literal.pos === -1 && literal.end === -1 && ts.isImportDeclaration(literal.parent);
        if (helper) {
          check(files.get('package.json')?.kind === 'package' &&
            files.get('node_modules/tslib/package.json')?.kind === 'package',
            'expected captured project and tslib package metadata');
        } else {
          check(spec.length <= 4096 && /^\.{1,2}\/[A-Za-z0-9._/-]+\.js$/.test(spec) &&
            !spec.split('/').includes('node_modules'), 'expected a local relative .js specifier');
        }
        // Normalize relative to the logical ID. An absolute normalization
        // would allow ../project/dep.js to leave and re-enter the root.
        check(!posix.join(posix.dirname(from), spec).startsWith('../'), 'path outside project');
        const resolutionMode = ts.getModeForUsageLocation(source, literal, opts);
        check(resolutionMode === ts.ModuleKind.ESNext, 'unsupported resolution mode');
        const start = probes.length;
        const result = ts.resolveModuleName(spec, containingFile, opts, host, undefined, redirect, resolutionMode);
        const to = result.resolvedModule ? projectPath(result.resolvedModule.resolvedFileName) : null;
        if (to) {
          check(['module', 'declaration'].includes(files.get(to)?.kind) && to.endsWith('.ts'),
            'unsupported dependency kind');
        }
        if (helper) check(to === 'node_modules/tslib/index.d.ts',
          'expected the captured tslib declaration');
        const kind = helper ? { kind: 'helper', typeOnly: false } : requestKind(ts, literal);
        edges.push({ from, specifier: units(spec), to, ...kind, probes: probes.slice(start) });
        return result;
      });
    },
  };

  // TS may silently omit a root with an unsupported extension.
  const rootNames = payload.roots.map(path => {
    check(path.endsWith('.ts') && !ts.isDeclarationFileName(path) &&
      !path.split('/').includes('node_modules'), 'unsupported root module');
    return root + '/' + path;
  });
  const configDiagnostics = payload.configs.length
    ? checkConfig(ts, readFile(root + '/tsconfig.json'), options, rootNames) : [];
  const program = ts.createProgram({ rootNames, options, host, configFileParsingDiagnostics: configDiagnostics });
  // W05 can name only successful module-to-module edges. Keep declarations
  // and unresolved lookups in the richer compiler record above.
  const declared = edges.filter(e => files.get(e.from).kind === 'module' && files.get(e.to)?.kind === 'module')
    .map(({ from, specifier, to }) => ({ from, specifier, to }));
  check(same(declared, payload.edges), 'compiler edges differ from snapshot');
  return { program, options, edges, probes, configDiagnostics };
}
