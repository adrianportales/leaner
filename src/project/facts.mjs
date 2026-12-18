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
    if (depth > 16) throw new Error('Diagnostic message chain too deep');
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

// Index all syntax before asking about bindings, including references to
// declarations later in the same file or in a cyclic import. A node ID is
// local to its snapshot and file. Ties at one UTF-16 offset use source order.
function indexSyntax(ts, file, kinds, records) {
  const nodes = [], offsets = new Map();
  function visit(node, depth, scope) {
    if (depth > 256) throw new Error('FrontendFacts syntax depth limit');
    if (records.size >= 16384) throw new Error('FrontendFacts syntax node limit');
    const start = node === file ? 0 : node.getStart(file);
    const end = node.end;
    const kind = kinds[node.kind];
    if (!kind || node.kind === ts.SyntaxKind.Unknown || records.has(node) ||
        start < 0 || start > end || end > file.text.length) {
      throw new Error('Invalid syntax at ' + fileId(file) + ':' + start);
    }
    const ordinal = offsets.get(start) ?? 0;
    offsets.set(start, ordinal + 1);
    const id = start + '.' + ordinal;
    const row = { id, kind, start, end, children: [] };
    if (scope) row.scope = scope;
    if (ts.nodeIsMissing(node)) row.missing = true;
    if (ts.isToken(node)) {
      row.raw = file.text.slice(start, end);
      if (typeof node.text === 'string') row.text = node.text;
    }
    if (typeof node.isTypeOnly === 'boolean') row.typeOnly = node.isTypeOnly;
    if (typeof node.operator === 'number') {
      const operator = ts.tokenToString(node.operator);
      if (operator) row.operator = operator;
    }
    if (ts.isVariableDeclarationList(node)) {
      const flags = node.flags & ts.NodeFlags.BlockScoped;
      if (flags & ts.NodeFlags.Using) row.mode = flags === ts.NodeFlags.AwaitUsing ? 'await using' : 'using';
      else row.mode = flags === ts.NodeFlags.Const ? 'const' : flags === ts.NodeFlags.Let ? 'let' : 'var';
    }
    nodes.push(row);
    records.set(node, row);
    // Lexical context is separate from the checker's binding for a use.
    const childScope = ts.isBlockScope(node, node.parent) || ts.isClassLike(node) ? id : scope;
    ts.forEachChild(node, child => {
      row.children.push(visit(child, depth + 1, childScope));
    });
    return id;
  }
  visit(file, 0);
  return nodes;
}

function advisory(ts, checker, node, reference) {
  const data = {};
  if (ts.isExpression(node)) {
    data.type = checker.typeToString(checker.getTypeAtLocation(node), node);
    const contextual = checker.getContextualType(node);
    if (contextual) data.contextualType = checker.typeToString(contextual, node);
  }
  if (ts.isCallExpression(node) || ts.isNewExpression(node)) {
    const signature = checker.getResolvedSignature(node);
    if (signature) {
      data.signature = { text: checker.signatureToString(signature, node) };
      const declaration = signature.getDeclaration();
      if (declaration) data.signature.declaration = reference(declaration);
    }
  }
  if (ts.isEnumMember(node) || ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
    const value = checker.getConstantValue(node);
    if (typeof value === 'number') {
      const bits = Buffer.alloc(8);
      bits.writeDoubleBE(value);
      data.constant = { binary64: bits.toString('hex') };
    } else if (typeof value === 'string') {
      data.constant = { string: value };
    }
  }
  return data;
}

function collectBindings(ts, checker, files, records, kinds) {
  const symbols = new Map();
  const flags = ts.SymbolFlags;
  function reference(declaration) {
    const source = declaration.getSourceFile();
    const file = fileId(source);
    if (source.fileName.startsWith(root)) {
      const row = records.get(declaration);
      if (!row) throw new Error('Unindexed declaration in ' + file);
      return { file, node: row.id };
    }
    // Libraries have their own byte identities, outside the project AST.
    return { file, start: declaration.getStart(source), end: declaration.end, kind: kinds[declaration.kind] };
  }
  function binding(symbol, depth = 0) {
    if (depth > 256) throw new Error('FrontendFacts alias depth limit');
    const declarations = symbol?.getDeclarations();
    if (!declarations?.length) return;
    const first = reference(declarations[0]);
    const anchor = first.node ?? (first.start + '-' + first.end);
    // A parameter property can have two distinct bindings at one syntax
    // position. Instantiated copies of the same binding share its key.
    const id = first.file + ':' + anchor + (symbol.flags & flags.Property ? ':property' : '');
    if (symbols.has(id)) return symbols.get(id);
    const alias = !!(symbol.flags & flags.Alias);
    const target = alias ? checker.getAliasedSymbol(symbol) : symbol;
    const spaces = [];
    const meaning = checker.isUnknownSymbol(target) ? 0 : target.flags;
    if (meaning & flags.Value && !(alias && checker.getTypeOnlyAliasDeclaration(symbol))) spaces.push('value');
    if (meaning & flags.Type) spaces.push('type');
    if (meaning & flags.Namespace) spaces.push('namespace');
    const name = ts.isSourceFile(declarations[0]) ? first.file : symbol.getName();
    const data = { id, name, spaces, declarations: declarations.map(reference) };
    symbols.set(id, data);
    if (alias) {
      const immediate = binding(checker.getImmediateAliasedSymbol(symbol), depth + 1);
      if (immediate) data.alias = immediate.id;
      else data.unresolvedAlias = true;
    }
    return data;
  }
  for (const [node, row] of records) {
    if (row.missing) continue;
    if (ts.isIdentifier(node) || ts.isPrivateIdentifier(node) || ts.isStringLiteralLike(node)) {
      let symbol = checker.getSymbolAtLocation(node);
      if (ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node) {
        const property = binding(symbol);
        if (property) row.property = property.id;
        symbol = checker.getShorthandAssignmentValueSymbol(node.parent);
      }
      const resolved = binding(symbol);
      if (resolved) row.symbol = resolved.id;
    }
    const facts = advisory(ts, checker, node, reference);
    if (Object.keys(facts).length) row.advisory = facts;
  }
  for (const [file, row] of files) {
    const module = checker.getSymbolAtLocation(file);
    if (!module) continue;
    for (const exported of checker.getExportsOfModule(module)) {
      const entry = binding(exported);
      if (entry) row.exports.push({ name: exported.getName(), symbol: entry.id, spaces: entry.spaces });
    }
  }
  return [...symbols.values()];
}

export function collectFacts(ts, program, configDiagnostics = program.getConfigFileParsingDiagnostics(), emitDiagnostics = []) {
  const diagnostics = collectDiagnostics(ts, program, configDiagnostics, emitDiagnostics);
  const options = program.getCompilerOptions();
  const gaps = options.noCheck ? [{ kind: 'noCheck' }] : [];
  // Prefer canonical names to reverse enum aliases like FirstStatement.
  const kinds = [];
  for (const [name, id] of Object.entries(ts.SyntaxKind)) {
    if (typeof id === 'number') kinds[id] ??= name;
  }
  const files = new Map(), records = new Map();
  for (const file of program.getSourceFiles()) {
    const pragmas = auditChecks(ts, file, options, gaps);
    if (!file.fileName.startsWith(root)) continue;
    files.set(file, {
      file: fileId(file), goal: ts.isExternalModule(file) ? 'module' : 'script',
      declaration: file.isDeclarationFile, pragmas,
      nodes: indexSyntax(ts, file, kinds, records), exports: [],
    });
  }
  const symbols = collectBindings(ts, program.getTypeChecker(), files, records, kinds);
  return { diagnostics, gaps, files: [...files.values()], symbols };
}
