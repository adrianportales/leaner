// Observe the *real* program.emit callback. Do not add a transformer,
// regenerate a module, follow a map URL or write to the host filesystem.
import { createHash } from 'node:crypto';
import { namespace } from './decode.mjs';

const root = '/project/';
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');

function relative(name) {
  if (!name.startsWith(root)) throw new Error('Unexpected project output or source');
  return name.slice(root.length);
}

function planWrites(program, payload) {
  const expected = new Map();
  const options = program.getCompilerOptions();
  for (const source of program.getSourceFiles()) {
    if (source.isDeclarationFile) continue;
    const file = relative(source.fileName);
    if (!file.endsWith('.ts')) throw new Error('Unsupported source for project output');
    const base = 'dist/' + file.slice(0, -3);
    function expect(ext, kind) {
      const path = base + ext;
      if (expected.has(path)) throw new Error('Duplicate project output');
      expected.set(path, { file, kind });
    }
    if (!options.noEmit && !options.emitDeclarationOnly) {
      expect('.js', 'javascript');
      if (options.sourceMap) expect('.js.map', 'sourceMap');
    }
    if (!options.noEmit && options.declaration) {
      expect('.d.ts', 'declaration');
      if (options.declarationMap) expect('.d.ts.map', 'declarationMap');
    }
  }
  namespace([...payload.files, ...payload.aliases].map(f => f.path).concat([...expected.keys()]));
  return expected;
}

// The pinned emitter hands writeFile its transformed SourceFiles. Retain
// only source statement identities and output relationships. These are
// compiler hints, not a semantics proof or a source-map interpretation.
function provenance(ts, original, transformed, path, text) {
  const helpers = [];
  const seen = new Set();
  function visit(node) {
    for (const helper of ts.getEmitHelpers(node) ?? []) {
      if (seen.has(helper.name)) continue;
      seen.add(helper.name);
      helpers.push({
        name: helper.name, scoped: helper.scoped, binding: helper.importName ?? null,
        digest: typeof helper.text === 'string' ? sha256(helper.text) : null,
        dependencies: (helper.dependencies ?? []).map(h => h.name),
      });
    }
    ts.forEachChild(node, visit);
  }
  visit(transformed);
  const links = new Map();
  for (const node of transformed.statements) {
    const source = ts.getOriginalNode(node);
    const kinds = links.get(source) ?? [];
    if (!ts.isNotEmittedStatement(node)) kinds.push(ts.Debug.formatSyntaxKind(node.kind));
    links.set(source, kinds);
  }
  const statements = original.statements.map(node => {
    const forms = links.get(node) ?? [];
    const elided = links.has(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node);
    const status = forms.length ? 'emitted' : elided ? 'erased' : 'unknown';
    return { start: node.getStart(original), end: node.end, forms, status };
  });

  // Record actual generated export spans separately. Even a type-only
  // source can generate a module marker with no runtime bindings.
  const generated = ts.createSourceFile(path, text, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const exports = [], bindings = new Map();
  for (const node of generated.statements) {
    const declared = [];
    function binding(name) {
      if (ts.isIdentifier(name)) declared.push(name.text);
      else for (const item of name.elements) if (!ts.isOmittedExpression(item)) binding(item.name);
    }
    if (ts.isVariableStatement(node)) {
      for (const d of node.declarationList.declarations) binding(d.name);
    } else if (ts.isImportDeclaration(node) && node.importClause) {
      const { name, namedBindings } = node.importClause;
      if (name) binding(name);
      if (namedBindings && ts.isNamespaceImport(namedBindings)) binding(namedBindings.name);
      else if (namedBindings) for (const item of namedBindings.elements) binding(item.name);
    } else if ((ts.isFunctionDeclaration(node) || ts.isClassDeclaration(node)) && node.name) {
      binding(node.name);
    }
    for (const name of declared) bindings.set(name, (bindings.get(name) ?? 0) + 1);
    if (!ts.isExportDeclaration(node) && !ts.isExportAssignment(node) &&
        !node.modifiers?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) continue;
    const star = ts.isExportDeclaration(node) && !node.exportClause;
    const names = [];
    if (ts.isExportAssignment(node) || node.modifiers?.some(m => m.kind === ts.SyntaxKind.DefaultKeyword)) {
      names.push('default');
    } else if (ts.isExportDeclaration(node)) {
      const clause = node.exportClause;
      if (clause && ts.isNamespaceExport(clause)) names.push(clause.name.text);
      else if (clause) for (const item of clause.elements) names.push(item.name.text);
    } else names.push(...declared);
    exports.push({ start: node.getStart(generated), end: node.end, names, star });
  }
  for (const helper of helpers) {
    helper.collision = !helper.scoped && (bindings.get(helper.binding) ?? 0) > 1;
  }
  return { path, source: relative(original.fileName), statements, exports, helpers };
}

export function captureWrites(ts, program, payload) {
  const expected = planWrites(program, payload);
  const outputs = [], origins = [];
  let total = 0;
  const written = new Set();
  const result = program.emit(undefined, (name, text, bom, _onError, sourceFiles) => {
    const path = relative(name);
    if (written.has(path)) throw new Error('Duplicate project output');
    const spec = expected.get(path);
    const sources = sourceFiles?.map(s => relative(s.fileName));
    if (!spec || sources?.length !== 1 || sources[0] !== spec.file) {
      throw new Error('Unexpected project output or origin');
    }
    const bytes = Buffer.from((bom ? '\ufeff' : '') + text, 'utf8');
    total += bytes.length;
    if (total > 4 * 1024 * 1024) throw new Error('Project output limit exceeded');
    written.add(path);
    outputs.push({ path, kind: spec.kind, sources, bytes: bytes.toString('hex'), digest: sha256(bytes) });
    if (spec.kind === 'javascript') {
      const file = sourceFiles[0];
      origins.push(provenance(ts, program.getSourceFile(file.fileName), file, path, text));
    }
  });
  const missing = [...expected.keys()].filter(path => !written.has(path));
  return { outputs, origins, missing, emitSkipped: result.emitSkipped, emitDiagnostics: result.diagnostics };
}

export function decideAdmission(bundle, facts) {
  const reasons = [];
  if (facts.diagnostics.some(d => d.category === 'Error')) reasons.push('diagnostics');
  if (facts.gaps.length) reasons.push('unchecked');
  if (facts.edges?.some(e => e.to === null)) reasons.push('unresolved');
  if (bundle.origins.some(o => o.helpers.some(h => h.collision))) reasons.push('helper-collision');
  if (bundle.emitSkipped) reasons.push('skipped');
  if (bundle.missing.length) reasons.push('incomplete');
  if (!bundle.outputs.some(o => o.kind === 'javascript')) reasons.push('no-executable');
  return reasons;
}
