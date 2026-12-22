// Only parse stdin. Never load the input as a module or resolve its imports.
const fs = require('node:fs');
const acorn = require(process.argv[1]);
if (acorn.version !== '8.15.0') throw new Error('Expected Acorn 8.15.0. Run npm ci.');

const nodes = [];
const stack = [];
// Function source starts at the MethodDefinition, after a class's
// static modifier and any whitespace or comments following it.
const afterStatic = new Map();
let lastStatic;
function token(t) {
  if (lastStatic != null) afterStatic.set(lastStatic, t.start);
  lastStatic = t.value === 'static' ? t.start : undefined;
}
function index(node, depth) {
  const id = nodes.length;
  nodes.push(null);
  stack.push({ node, depth, id });
  return id;
}

// Reuse the flat syntax transport. Keep Number bits even for literal overflow,
// and convert BigInt literals directly to decimal without passing through Number.
function units(s) {
  return Array.from({ length: s.length }, (_, i) => s.charCodeAt(i));
}

function flatten(root) {
  index(root, 0);
  while (stack.length) {
    const { node, depth, id } = stack.pop();
    if (depth > Number(process.argv[2])) return { overflow: true };
    const children = {};
    const out = nodes[id] = { kind: node.type, start: node.start, end: node.end, depth, children };
    for (const [key, value] of Object.entries(node)) {
      if (value?.type) children[key] = index(value, depth + 1);
      if (Array.isArray(value)) {
        // Each elision still advances a destructuring iterator.
        const items = (node.type === 'ArrayPattern' || node.type === 'ArrayExpression') && key === 'elements'
          ? value.map(n => n ?? { type: 'Elision', start: node.start }) : value.filter(Boolean);
        children[key] = items.map(n => index(n, depth + 1));
      }
    }
    // A missing element is an array hole, distinct from undefined. The
    // scalar layout supports dense arrays only.
    if (node.type === 'ArrayExpression' && node.elements.includes(null)) out.kind = 'SparseArray';
    if (node.prefix) out.prefix = true;
    if (node.optional) out.optional = true;
    if (node.method) out.method = true;
    if (node.static) out.static_member = true;
    if (node.static && node.type === 'MethodDefinition') {
      out.source_start = definitionStarts.get(node) ?? afterStatic.get(node.start);
    }
    if (node.type === 'DynamicFunction') {
      out.units = units(node.code);
      out.fragment_split = node.split;
    }
    if (node.type === 'EvalFragment') {
      out.units = units(node.code);
      out.eval_context = node.context;
    }
    if (node.shorthand) out.shorthand = true;
    if (node.computed || node.generator || node.async) out.original = node.type;
    if (node.computed) out.computed = true;
    if (node.generator) out.generator = true;
    if (node.async) out.asynchronous = true;
    if (node.await) out.await_loop = true;
    if (node.delegate) out.delegate = true;
    if (node.computed) out.kind = 'ComputedMember';
    if (node.async || node.generator) out.kind = 'AsyncOrGenerator';
    if (node.directive !== undefined) {
      out.kind = 'Directive';
      // Acorn supplies the spelling within the quotes. Escaped spellings
      // such as "use\\x20strict" do not introduce strict code.
      out.text = node.directive;
    }
    if (node.kind) out.declaration = node.kind;
    if (node.operator) out.operator = node.operator;
    if (node.type === 'Identifier' || node.type === 'PrivateIdentifier') out.text = node.name;
    if (node.type === 'TemplateElement') {
      out.raw_units = units(node.value.raw);
      if (node.value.cooked == null) out.cooked_missing = true;
      else out.units = units(node.value.cooked);
    }
    if (node.regex) {
      out.kind = 'RegExp';
      out.units = units(node.regex.pattern);
      out.text = node.regex.flags;
    } else if (node.type === 'Literal') {
      const value = node.value;
      out.kind = value === null ? 'null' : typeof value;
      if (typeof value === 'string') {
        out.units = units(value);
      } else if (typeof value === 'number') {
        if (Number.isSafeInteger(value) && value >= 0) out.constant = value;
        if (!/^(0|[1-9][0-9]*)$/.test(node.raw)) out.non_decimal = true;
        const bytes = Buffer.alloc(8);
        bytes.writeDoubleBE(value);
        out.text = bytes.toString('hex');
      } else if (typeof value === 'bigint' || typeof value === 'boolean') {
        out.text = String(value);
        if (typeof value === 'bigint' && node.raw !== out.text + 'n') out.non_decimal = true;
      }
    }
  }
  return { nodes };
}

const source = fs.readFileSync(0, 'utf8');
try {
  const sourceType = process.argv[3] === 'heap-script' ? 'script' : 'module';
  const root = acorn.parse(source, { ecmaVersion: 2025, sourceType, onToken: token });
  if (process.argv[3]?.startsWith('heap-')) collectFragments(root);
  process.stdout.write(JSON.stringify(flatten(root)));
} catch (error) {
  if (error instanceof RangeError) {
    process.stdout.write(JSON.stringify({ overflow: true }));
  } else if (error instanceof SyntaxError) {
    process.stdout.write(JSON.stringify({ errors: [
      { offset: error.pos, code: 'JS_SYNTAX', message: error.message },
    ] }));
  } else throw error;
}
