// Data from one sealed TypeScript 5.9.3 Program. Project identity and
// compiler/library bytes belong to the enclosing snapshot. Keep the absolute
// virtual /lib/ namespace distinct from relative project file IDs.
const root = '/project/';
const fileId = file => file.fileName.startsWith(root) ? file.fileName.slice(root.length) : file.fileName;

function location(file, start, length) {
  if (!file) return {};
  const result = { file: fileId(file) };
  if (start === undefined) return result;
  const { line, character } = file.getLineAndCharacterOfPosition(start);
  return { ...result, start, length, line: line + 1, column: character + 1 };
}

function collectDiagnostics(ts, program, config, emit) {
  const rows = [];
  const options = program.getCompilerOptions();
  const category = d => ts.DiagnosticCategory[d.category];
  function chain(d, depth = 0) {
    if (depth > 32) throw new Error('Diagnostic message chain too deep');
    return {
      category: category(d), code: d.code, message: d.messageText,
      next: (d.next ?? []).map(child => chain(child, depth + 1)),
    };
  }
  function diagnostic(d) {
    const data = {
      category: category(d), code: d.code,
      ...location(d.file, d.start, d.length),
      message: ts.flattenDiagnosticMessageText(d.messageText, '\n'),
    };
    if (typeof d.messageText !== 'string') data.chain = chain(d.messageText);
    if (d.relatedInformation) data.related = d.relatedInformation.map(diagnostic);
    return data;
  }
  function add(phase, diagnostics) {
    for (const d of diagnostics) rows.push({ phase, ...diagnostic(d) });
  }
  // Preserve phase and order, including a diagnostic repeated by emit.
  add('config', config);
  add('options', program.getOptionsDiagnostics());
  add('syntactic', program.getSyntacticDiagnostics());
  add('global', program.getGlobalDiagnostics());
  add('semantic', program.getSemanticDiagnostics());
  if (options.declaration || options.composite) add('declaration', program.getDeclarationDiagnostics());
  add('emit', emit);
  return rows;
}

// These are the pinned parser's own suppression ranges and effective file
// pragma. Rescanning as plain text would misclassify regex, JSX and templates.
function auditChecks(ts, file, options, gaps) {
  const id = fileId(file);
  if (options.skipLibCheck && file.isDeclarationFile) gaps.push({ kind: 'skipLibCheck', file: id });
  if (options.skipDefaultLibCheck && file.hasNoDefaultLib) gaps.push({ kind: 'skipDefaultLibCheck', file: id });
  const js = file.scriptKind === ts.ScriptKind.JS || file.scriptKind === ts.ScriptKind.JSX;
  const check = file.checkJsDirective;
  if (check && !check.enabled) {
    gaps.push({ kind: '@ts-nocheck', ...location(file, check.pos, check.end - check.pos) });
  } else if (js && !check && !options.checkJs) {
    gaps.push({ kind: 'uncheckedJs', file: id });
  }
  for (const { type, range } of file.commentDirectives ?? []) {
    const kind = type === ts.CommentDirectiveType.ExpectError ? '@ts-expect-error' : '@ts-ignore';
    gaps.push({ kind, ...location(file, range.pos, range.end - range.pos) });
  }
  const pragmas = [];
  for (const kind of ['ts-check', 'ts-nocheck']) {
    const entries = file.pragmas.get(kind);
    if (!entries) continue;
    for (const { range } of [entries].flat()) {
      pragmas.push({ kind: '@' + kind, start: range.pos, end: range.end });
    }
  }
  return pragmas.sort((a, b) => a.start - b.start);
}

export function collectFacts(ts, program, configDiagnostics = program.getConfigFileParsingDiagnostics(), emitDiagnostics = []) {
  const diagnostics = collectDiagnostics(ts, program, configDiagnostics, emitDiagnostics);
  const options = program.getCompilerOptions();
  const gaps = options.noCheck ? [{ kind: 'noCheck' }] : [];
  const files = [];
  for (const file of program.getSourceFiles()) {
    const pragmas = auditChecks(ts, file, options, gaps);
    if (!file.fileName.startsWith(root)) continue;
    files.push({
      file: fileId(file), goal: ts.isExternalModule(file) ? 'module' : 'script',
      declaration: file.isDeclarationFile, pragmas,
    });
  }
  return { diagnostics, gaps, files, symbols: [] };
}
