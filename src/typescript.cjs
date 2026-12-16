// Adapter to the pinned TypeScript compiler API. The only program input is
// stdin. The Rust compiler consumes syntax, symbol identities and diagnostics.
const fs = require('node:fs');
const path = require('node:path');
const ts = require(process.argv[1]);
if (ts.version !== '5.9.3') throw new Error('Expected TypeScript 5.9.3. Run npm ci.');

const options = {
  target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
  moduleDetection: ts.ModuleDetectionKind.Force,
  noLib: true, types: [], noResolve: true, skipLibCheck: true, noEmit: true,
  strict: true, noImplicitReturns: true, noUncheckedIndexedAccess: true,
  exactOptionalPropertyTypes: true,
};
const root = '/input.ts';
const files = new Map();
for (const lib of ['es5', 'es2015.core', 'es2015.symbol', 'es2015.iterable', 'es2020.bigint']) {
  const name = 'lib.' + lib + '.d.ts';
  const dir = path.dirname(ts.getDefaultLibFilePath(options));
  files.set('/' + name, fs.readFileSync(path.join(dir, name), 'utf8'));
}
const host = {
  getCurrentDirectory: () => '/', getCanonicalFileName: name => name,
  getDefaultLibFileName: () => '/lib.es5.d.ts', getNewLine: () => '\n',
  useCaseSensitiveFileNames: () => true,
  fileExists: name => files.has(name), readFile: name => files.get(name),
  writeFile() { throw new Error('TypeScript emit is disabled'); },
  getSourceFile(name, target) {
    if (files.has(name)) return ts.createSourceFile(name, files.get(name), target, true);
  },
};

// SyntaxKind's reverse map contains range aliases such as FirstStatement.
const kinds = [];
for (const [name, id] of Object.entries(ts.SyntaxKind)) {
  if (typeof id === 'number') kinds[id] ??= name;
}

function syntaxTree(file, checker) {
  const nodes = [], symbols = new Map();
  const children = [
    'statements', 'name', 'type', 'modifiers', 'typeParameters', 'heritageClauses',
    'members', 'parameters', 'body', 'asteriskToken', 'initializer', 'declarationList',
    'declarations', 'questionToken', 'dotDotDotToken', 'expression', 'thenStatement',
    'elseStatement', 'awaitModifier', 'statement', 'elementType', 'typeName',
    'typeArguments', 'operand', 'left', 'right', 'operatorToken', 'condition',
    'whenTrue', 'whenFalse', 'arguments', 'questionDotToken', 'properties',
    'objectAssignmentInitializer', 'elements',
  ];
  // Only cross the JSON boundary with source children, never parent pointers,
  // internal compiler state or a cyclic symbol graph.
  function visit(node, depth) {
    const index = nodes.length;
    const out = {kind: kinds[node.kind], start: node.getStart(file), depth, children: {}};
    nodes.push(out);
    if (ts.isIdentifier(node)) {
      const symbol = ts.isShorthandPropertyAssignment(node.parent) && node.parent.name === node
        ? checker.getShorthandAssignmentValueSymbol(node.parent)
        : checker.getSymbolAtLocation(node);
      if (symbol) {
        if (!symbols.has(symbol)) symbols.set(symbol, symbols.size);
        out.symbol = symbols.get(symbol);
        if (symbol.valueDeclaration?.getSourceFile().isDeclarationFile) out.library = symbol.name;
      }
    }
    if (ts.isEnumMember(node)) {
      const value = checker.getConstantValue(node);
      if (typeof value === 'number') out.constant = value;
    }
    if (ts.isVariableDeclarationList(node)) {
      const flags = node.flags & ts.NodeFlags.BlockScoped;
      out.declaration = flags === ts.NodeFlags.Const ? 'const' : flags === ts.NodeFlags.Let ? 'let' : 'var';
    }
    if (typeof node.operator === 'number') out.operator = ts.tokenToString(node.operator);
    if (ts.isNumericLiteral(node) || ts.isBigIntLiteral(node)) out.text = node.getText(file);
    else if (node !== file && typeof node.text === 'string') {
      if (node.text.isWellFormed()) out.text = node.text;
      else out.invalid_unicode = true;
    } else if (ts.isToken(node)) out.text = ts.tokenToString(node.kind);
    for (const key of children) {
      const child = node[key];
      if (Array.isArray(child)) out.children[key] = child.map(n => visit(n, depth + 1));
      else if (typeof child?.kind === 'number') out.children[key] = visit(child, depth + 1);
    }
    return index;
  }
  visit(file, 0);
  return nodes;
}

function diagnostics(errors) {
  return errors.map(d => ({
    code: 'TS' + d.code, offset: d.start ?? 0,
    message: ts.flattenDiagnosticMessageText(d.messageText, '\n').toWellFormed(),
  }));
}

function analyze(text) {
  files.set(root, text);
  const program = ts.createProgram([...files.keys()], options, host);
  const file = program.getSourceFile(root);
  const syntax = program.getSyntacticDiagnostics(file);
  if (syntax.length) return {errors: diagnostics(syntax)};
  const scanner = ts.createScanner(file.languageVersion, false, file.languageVariant, text);
  const comments = [];
  for (let t = scanner.scan(); t !== ts.SyntaxKind.EndOfFileToken; t = scanner.scan()) {
    if (t === ts.SyntaxKind.SingleLineCommentTrivia || t === ts.SyntaxKind.MultiLineCommentTrivia) {
      comments.push([scanner.getTokenStart(), scanner.getTokenText()]);
    }
  }
  const references = !!(file.referencedFiles.length || file.typeReferenceDirectives.length ||
    file.libReferenceDirectives.length || file.hasNoDefaultLib);
  const errors = diagnostics([...program.getGlobalDiagnostics(), ...program.getSemanticDiagnostics(file)]);
  const nodes = errors.length ? [] : syntaxTree(file, program.getTypeChecker());
  return {comments, references, errors, nodes};
}

try {
  process.stdout.write(JSON.stringify(analyze(fs.readFileSync(0, 'utf8'))));
} catch (error) {
  if (!(error instanceof RangeError && /call stack/i.test(error.message))) throw error;
  process.stdout.write(JSON.stringify({overflow: true}));
}
