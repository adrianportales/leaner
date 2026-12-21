// Parser-side inventory for CreateDynamicFunction. Candidate discovery may
// be conservative. Lean performs ordinary calls, constructor checks and
// conversions before matching the actual strings, including every code unit.
// This adapter never invokes any source function, including toString hooks.
const definitionStarts = new WeakMap();
const constructorPrefixes = new Map([
  ['Function', 'function'], ['GeneratorFunction', 'function*'],
  ['AsyncFunction', 'async function'], ['AsyncGeneratorFunction', 'async function*'],
]);

function* descendants(root, scopes) {
  const work = [root];
  while (work.length) {
    const node = work.pop();
    const parent = scopes?.get(node);
    const scope = scopes && (!parent || node.type === 'BlockStatement')
      ? {parent, bindings: new Map()} : parent;
    if (scopes) scopes.set(node, scope);
    yield node;
    function push(child) {
      if (scopes) scopes.set(child, scope);
      work.push(child);
    }
    for (const value of Object.values(node)) {
      if (value?.type) push(value);
      else if (Array.isArray(value)) {
        for (const element of value) if (element?.type) push(element);
      }
    }
  }
}

function parseFragment(code) {
  const starts = new Map();
  let last;
  const tree = acorn.parse(code, {
    ecmaVersion: 2025, sourceType: 'script',
    onToken(t) {
      if (last != null) starts.set(last, t.start);
      last = t.value === 'static' ? t.start : undefined;
    },
  });
  for (const n of descendants(tree)) {
    if (n.static && n.type === 'MethodDefinition') definitionStarts.set(n, starts.get(n.start));
  }
  return tree;
}

// Parse both components separately, then validate early errors that
// depend on the complete function (e.g. strict mode and duplicate names).
// Require the generated braces to be the actual body delimiters.
function parseConstructor(prefix, params, body) {
  const open = prefix + ' anonymous(';
  const mid = '\n) {\n';
  const build = (p, b) => open + p + mid + b + '\n}';
  const check = (p, b) => {
    const text = build(p, b);
    const items = parseFragment(text).body;
    const fn = items[0];
    if (items.length !== 1 || fn.type !== 'FunctionDeclaration' ||
        fn.end !== text.length || fn.body.start !== open.length + p.length + mid.length - 2) {
      return null;
    }
    return fn;
  };
  const code = build(params, body);
  let definition = null;
  try {
    definition = check(params, '') && check('', body) && check(params, body);
  } catch (e) {
    if (!(e instanceof SyntaxError)) throw e;
  }
  return {type: 'DynamicFunction', start: 0, end: 0, code, split: params.length, definition};
}

function memberName(n) {
  if (n?.type !== 'MemberExpression') return;
  if (!n.computed) return n.property.name;
  if (n.property.type === 'Literal') return n.property.value;
}

// Bound repeated expansion, deeply nested quotations and self-references.
// A string outside these limits remains unavailable to the runtime.
const maxFragment = 131072;
function candidates(root, offer) {
  const scopes = new WeakMap();
  const calls = [];
  for (const n of descendants(root, scopes)) {
    if (n.type === 'VariableDeclarator' && n.id.type === 'Identifier' && n.init) {
      scopes.get(n).bindings.set(n.id.name, n.init);
    } else if (n.type === 'ClassDeclaration' && n.id && n.superClass) {
      scopes.get(n).bindings.set(n.id.name, n.superClass);
    } else if (n.type === 'CallExpression' || n.type === 'NewExpression') {
      calls.push(n);
    }
  }

  function unwrap(n, depth = 0) {
    if (!n || depth > 16) return;
    if (n.type === 'ChainExpression') return unwrap(n.expression, depth + 1);
    if (n.type === 'SequenceExpression') return unwrap(n.expressions.at(-1), depth + 1);
    if (n.type === 'Identifier') {
      for (let scope = scopes.get(n); scope; scope = scope.parent) {
        if (scope.bindings.has(n.name)) return unwrap(scope.bindings.get(n.name), depth + 1);
      }
    }
    return n;
  }

  function prefixes(n) {
    n = unwrap(n);
    const key = n?.type === 'Identifier' ? n.name : memberName(n);
    if (constructorPrefixes.has(key)) return [constructorPrefixes.get(key)];
    if (key === 'constructor') {
      const target = unwrap(n.object);
      if (target?.type === 'FunctionExpression' || target?.type === 'ArrowFunctionExpression') {
        return [(target.async ? 'async ' : '') + 'function' + (target.generator ? '*' : '')];
      }
      return constructorPrefixes.values();
    }
    return [];
  }

  let budget = 0;
  function string(n, depth = 0) {
    if (++budget > 4096 || depth > 32) return;
    n = unwrap(n);
    if (!n) return;
    switch (n.type) {
      case 'Literal':
        if (!n.regex) return String(n.value);
        break;
      case 'Identifier':
        if (['undefined', 'NaN', 'Infinity'].includes(n.name)) return n.name;
        break;
      case 'BinaryExpression': {
        if (n.operator !== '+') return;
        const a = string(n.left, depth + 1);
        const b = string(n.right, depth + 1);
        if (a != null && b != null && a.length + b.length <= maxFragment) return a + b;
        break;
      }
      case 'TemplateLiteral': {
        let text = n.quasis[0].value.cooked;
        for (let i = 0; i < n.expressions.length; i++) {
          const part = string(n.expressions[i], depth + 1);
          if (part == null) return;
          text += part + n.quasis[i+1].value.cooked;
          if (text.length > maxFragment) return;
        }
        return text;
      }
      case 'ObjectExpression':
        // Syntactic hints only. The actual method still executes in Lean.
        for (const p of n.properties) {
          const f = p.value;
          if (p.key?.name !== 'toString' && memberName(p.key) !== 'toPrimitive') continue;
          if (!f?.body) continue;
          const result = f.body.type === 'BlockStatement'
            ? f.body.body.find(s => s.type === 'ReturnStatement')?.argument : f.body;
          if (result) return string(result, depth + 1);
        }
        break;
    }
  }

  function list(args, depth = 0) {
    if (!args || depth > 16 || ++budget > 4096) return;
    let size = 0;
    const out = [];
    for (const n of args) {
      if (n?.type === 'SpreadElement') {
        const nested = list(unwrap(n.argument)?.elements, depth + 1);
        if (!nested) return;
        for (const item of nested) { size += item.length + 1; out.push(item); }
      } else {
        const part = n === null ? 'undefined' : string(n);
        if (part == null) return;
        size += part.length + 1;
        out.push(part);
      }
      if (size > maxFragment || out.length > 4096) return;
    }
    return out;
  }

  for (const call of calls) {
    let target = unwrap(call.callee);
    let args = call.arguments;
    const method = memberName(target);
    if ((method === 'construct' || method === 'apply') && target.object.name === 'Reflect') {
      target = args[0];
      args = unwrap(args[method === 'construct' ? 1 : 2])?.elements;
    } else if (method === 'call' || method === 'apply') {
      target = target.object;
      args = method === 'call' ? args.slice(1) : unwrap(args[1])?.elements;
    }
    for (const prefix of prefixes(target)) {
      budget = 0;
      const parts = list(args);
      if (!parts) continue;
      const body = parts.pop() ?? '';
      offer(prefix, parts.join(','), body);
    }
  }
}

function collectFragments(root) {
  const fragments = [];
  const seen = new Set();
  let remaining = 1048576;
  for (let i = -1; i < fragments.length; i++) {
    const current = i < 0 ? root : fragments[i].definition;
    if (!current) continue;
    candidates(current, (prefix, params, body) => {
      const length = prefix.length + params.length + body.length + 24;
      if (fragments.length >= 128 || length > remaining) return;
      const key = JSON.stringify([prefix, params, body]);
      if (seen.has(key)) return;
      seen.add(key);
      remaining -= length;
      fragments.push(parseConstructor(prefix, params, body));
    });
  }
  if (fragments.length) root.fragments = fragments;
}
