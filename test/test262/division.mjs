import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { sha256 } from './support.mjs';

// Admit only this reviewed reduction. Never evaluate a supplied cache file.
const bytes = readFileSync(new URL('division.json', import.meta.url));
assert.equal(sha256(bytes), '4847dbd2591200a6bd04b672a0ef3a166536102a500d5dac75f96f818251082b');
export const expressions = JSON.parse(bytes).map(Object.freeze);
Object.freeze(expressions);
const ids = [4, 6, 5, 8].flatMap((count, i) =>
  Array.from({ length: count }, (_, j) => 'T' + [4, 8, 9, 10][i] + '_' + (j + 1)));
assert.equal(ids.length, 23);
assert.deepEqual(expressions.map(([id]) => id).filter(id => /^T\d+_\d+$/.test(id)), ids);
assert.equal(new Set(expressions.map(([id]) => id)).size, 32);

// Expected words are independent of all implementations. T9 #5 itself
// requires inequality. Also check both results: MAX / Infinity is +0,
// while 1 / (binary64 0.9) rounds to 0x1.1c71c71c71c72p+0.
export const words = Object.freeze({
  NaN: '7ff8000000000000',
  '0': '0000000000000000', '+0': '0000000000000000', '-0': '8000000000000000',
  'Number.NEGATIVE_INFINITY': 'fff0000000000000', 'Number.POSITIVE_INFINITY': '7ff0000000000000',
  'Number.MAX_VALUE': '7fefffffffffffff', '-Number.MAX_VALUE': 'ffefffffffffffff',
  'Number.MIN_VALUE': '0000000000000001', '-Number.MIN_VALUE': '8000000000000001',
  'nested-left': '0000000000000000', 'nested-right': '3ff1c71c71c71c72',
});

function bits(number) {
  if (Number.isNaN(number)) return words.NaN;
  const bytes = Buffer.alloc(8);
  bytes.writeDoubleBE(number);
  return bytes.toString('hex');
}

export function check(rows) {
  assert.equal(rows.length, expressions.length, 'missing or extra Test262 observations');
  for (const [i, [id, , label]] of expressions.entries()) {
    const [key, actual] = rows[i];
    assert.equal(key, id, 'observation identity mismatch at ' + i);
    const expected = words[label];
    assert.ok(expected, 'unknown expectation ' + label);
    if (label === 'nested-left' || label === 'nested-right') {
      assert.equal(actual, expected, id + ': grouping or quotient changed');
    } else if (/^[08]0{15}$/.test(expected) && /^[08]0{15}$/.test(actual)) {
      assert.equal(actual, expected, id + ': wrong zero sign');
    } else {
      assert.equal(actual, expected, id + ': binary64 mismatch');
    }
  }
}

// Rebuild the ordered failure conditions as well as observing each word.
// Returning false models the test's first throw. Reciprocal checks follow
// their primary check and are reached only after that check succeeds.
const groups = new Map();
for (const [i, [id, expr, label]] of expressions.entries()) {
  const name = id.split('_')[0];
  if (!groups.has(name)) groups.set(name, []);
  if (label === 'nested-right') continue;
  const equal = label === 'nested-left' || label === 'NaN';
  let other = label;
  if (label === 'nested-left') {
    assert.equal(expressions[i + 1][0], id + '_rhs');
    other = expressions[i + 1][1];
  }
  // All operands are Numbers. A failed isNaN check is x === x.
  const js = label === 'NaN' ? `Number.isNaN(${expr}) !== true`
    : `${expr} ${equal ? '===' : '!=='} ${other}`;
  const right = label === 'NaN' ? id : label === 'nested-left' ? id + '_rhs'
    : `(.lit (.number (JS.Number.ofBits 0x${words[label]})))`;
  const eq = `(.bin .strictEq ${id} ${right})`;
  groups.get(name).push({ js, lean: equal ? eq : `(.negated ${eq})` });
}

// The reference checks retain the original expression text.
function functions() {
  const values = expressions.map(([id, expr]) =>
    `export function ${id}() { return ${expr}; }`);
  for (const [name, guards] of groups) {
    const body = guards.map(g => `if (${g.js}) { return false; }`).join('\n');
    values.push(`export function ${name}() {\n${body}\nreturn true;\n}`);
  }
  return values.join('\n');
}

export async function nodeResults() {
  const js = Buffer.from(functions()).toString('base64');
  const module = await import('data:text/javascript;base64,' + js);
  for (const name of groups.keys()) assert.equal(module[name](), true, name + ' failed');
  return expressions.map(([id]) => [id, bits(module[id]())]);
}

// The local machine consumes a tree of literal values and divisions. Only
// signs on literal operands are folded here. No quotient is precomputed.
function tree(text, machine) {
  const tokens = text.split(/([/()])/).map(s => s.trim()).filter(Boolean);
  function operand() {
    const token = tokens.shift();
    if (token === '(') {
      const inner = quotient();
      assert.equal(tokens.shift(), ')');
      return inner;
    }
    const hex = words[token] ?? bits(Number(token));
    assert.notEqual(hex, words.NaN, 'unsupported operand ' + token);
    const literal = `(JS.Number.ofBits 0x${hex})`;
    return machine ? `(.lit (.number ${literal}))` : literal;
  }
  function quotient() {
    let left = operand();
    while (tokens[0] === '/') {
      tokens.shift();
      const right = operand();
      left = machine ? `(.bin .div ${left} ${right})` : `(JS.Number.div ${left} ${right})`;
    }
    return left;
  }
  const result = quotient();
  assert.equal(tokens.length, 0);
  return result;
}

const machineRunner = `
open Lemma.Source.Local

def observe (id : String) (expr : Expr) : IO Unit := do
  let some s := start (.ret expr) | throw (IO.userError s!"{id} rejected")
  let ([.returned (.number n)], .done) := machine.run 3 s
    | throw (IO.userError s!"{id} unexpected trace or residual state")
  IO.println s!"result {id} {n.toBits}"
`;

// #eval runs the evaluator. Separately require kernel reduction, including
// the complete local trace rather than just the final numeric word.
export function leanChecks(path) {
  assert.ok(['primitive', 'machine'].includes(path));
  const head = path === 'machine' ? 'import Lemma.Source.Local\n' + machineRunner
    : 'import Lemma.Runtime.Number';
  const checks = expressions.map(([id, expr, label]) => {
    const expected = `JS.Number.ofBits 0x${words[label]}`;
    if (path === 'machine') {
      return `def ${id} : Expr := ${tree(expr, true)}
#eval observe "${id}" ${id}
example : Observes (.ret ${id}) [.returned (.number (${expected}))] :=
  (observes_iff ..).mpr ⟨3, by decide⟩`;
    }
    const number = tree(expr, false);
    return `#eval IO.println s!"result ${id} {JS.Number.toBits ${number}}"
example : ${number} = ${expected} := by decide`;
  });
  for (const [name, guards] of groups) {
    if (path === 'machine') {
      const body = guards.reduceRight((tail, g) =>
        `(.seq (.branch ${g.lean} (.ret (.lit (.bool false))) .skip) ${tail})`,
      '(.ret (.lit (.bool true)))');
      checks.push(`def ${name} : Stmt := ${body}
example : Observes ${name} [.returned (.bool true)] :=
  (observes_iff ..).mpr ⟨100, by decide⟩`);
    }
  }
  return [head, 'set_option maxRecDepth 2048', ...checks].join('\n');
}
