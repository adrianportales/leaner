import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { test } from 'node:test';
import { compile, translate } from './support.mjs';

function rejected(source, options) {
  const result = compile(source, options);
  assert.equal(result.ok, false, source);
  assert.equal('code' in result, false, 'a failure must not leak partially translated Lean');
  const [diagnostic] = result.diagnostics;
  assert.match(diagnostic.code, /^(TS|L)\d+$/);
  assert.ok(diagnostic.line >= 1 && diagnostic.column >= 1 && diagnostic.message);
  return diagnostic;
}

test('output fingerprints the input and is independent of paths and previous compilations', () => {
  const text = 'export const yes = true;\r\nexport const no = !yes;\n';
  const code = translate(text, { fileName: 'a.ts' });
  assert.ok(code.includes(createHash('sha256').update(text).digest('hex')));
  assert.match(code, /^namespace Generated$/m);
  assert.match(code, /def «no» : Bool/);
  assert.ok(!code.includes('\r') && code.endsWith('\n'));
  translate('export const x = 2;', { numbers: 'int' });
  assert.equal(translate(text, { fileName: 'x\nend Generated' }), code);
  assert.notEqual(translate(text + '// comment'), code);
});

test('reject mode refuses number even in an inferred expression, int remains opt-in', () => {
  const src = 'export function two(n: number) { return n * 2; }';
  const diagnostic = rejected(src, { fileName: 'sample.ts', numbers: 'reject' });
  assert.equal(diagnostic.fileName, 'sample.ts');
  assert.equal(diagnostic.column, src.indexOf('number') + 1);
  assert.match(diagnostic.message, /--numbers js/);
  assert.match(rejected('const n = 12;', { numbers: 'reject' }).message, /--numbers js/);
  const code = translate(src, { numbers: 'int' });
  assert.match(code, /number.*Int/);
  assert.match(code, /def «two».*Int/);
});

test('TypeScript diagnostics point to the original file and offending line', () => {
  const d = rejected('const x = "a";\nconst b: boolean = x;', { fileName: 'type.ts' });
  assert.equal(d.fileName, 'type.ts');
  assert.equal(d.line, 2);
  assert.equal(d.code, 'TS2322');
  assert.match(rejected('export function (').code, /^TS/);
});

test('function dependencies precede callers and hex bigint literals keep their precision', () => {
  const code = translate('const f = (x: bigint) => g(x) + 0x2000_0000_0000_01n; function g(x: bigint) { return -x; }');
  assert.match(code, /9007199254740993/);
  assert.ok(code.indexOf('def «g»') < code.indexOf('def «f»'));
});

test('numeric mode never truncates unsupported literals', () => {
  for (const value of ['1.5', '1e-3000', '9_007_199_254_740_993', '1e100', 'Infinity', 'NaN']) {
    rejected('const x = ' + value + ';', { numbers: 'int' });
  }
});

test('raw user text cannot inject Lean through names, comments, or string escapes', () => {
  rejected('const x = true;', { namespace: 'X\naxiom hacked : False' });
  rejected('const x = true;', { namespace: '' });
  const invalid = compile('const x = true;', { numbers: 'exact' });
  assert.equal(invalid.ok, false);
  assert.equal(invalid.diagnostics[0].code, 'CLI_USAGE');
  const code = translate('/* -/ axiom hacked : False */ const $x = "a\\nend Generated\\n";');
  assert.doesNotMatch(code, /axiom|^end Generated\n.*end Generated/ms);
});

test('reserved Lean sort keywords cannot be used as namespaces', () => {
  for (const namespace of ['Type', 'Prop', 'Sort']) {
    assert.equal(rejected('const x = true;', { namespace }).code, 'L001');
  }
});

const unsupported = {
  'division by signed BigInt zero': 'const x = 4n / -0x0n;',
  'remainder with a possible zero divisor': 'function f(y: bigint) { return -5n % y; }',
  'coercive equality': 'function f(a: string, b: string) { return a == b; }',
  'string ordering': 'const x = "A" < "B";',
  'unpaired UTF-16 surrogate': 'const s = "\\ud800";',
  'narrowing by assertion': 'const x = 1n as bigint;',
  'unsafe types': 'function f(a: any) { return a; }',
  'mixed concatenation': 'const s = "n" + 1n;',
  'mutating globals': 'let n = 1n; function f() { n += 1n; return n; }',
  'object identity': 'interface P { x: bigint } function f(a: P, b: P) { return a === b; }',
  'structural widening': 'interface A { x: bigint } interface B { x: bigint; y: bigint } function f(b: B): A { return b; }',
  'object mutation': 'interface P { x: bigint } function f(p: P) { p.x = 0n; return p; }',
  'optional members': 'interface P { x?: bigint }',
  'prototype setter': 'interface P { __proto__: bigint } const p: P = { __proto__: 5n };',
  'direct recursion': 'function r(): bigint { return r(); }',
  'mutual recursion': 'function r(): bigint { return s(); } function s(): bigint { return r(); }',
  'indirect initialization before declaration': 'const x = f(); function f(): bigint { return y; } const y = 1n;',
  'calling an arrow before its initializer': 'const x = f(); function f(): bigint { return g(); } const g = () => 3n;',
  'imports': 'import type { Foo } from "./missing";',
  'top-level expressions': 'function f() { return true; } f();',
  'ambient declarations': 'declare function val(): bigint;',
  'default parameters': 'function f(a = 1n) { return a; }',
  'async': 'async function f() { return true; }',
  'overloads': 'function f(x: bigint): bigint; function f(x: bigint) { return x; }',
  'generic calls': 'function f<T>(x: T) { return x; }',
  'non-boolean conditions': 'function f(s: string) { if (s) return 1n; return 2n; }',
  'unbounded loops': 'function f() { while (true) {} }',
  'early exit from a fold': 'function f(xs: bigint[]) { for (const x of xs) return x; return 0n; }',
  'array indexing': 'function f(xs: bigint[]) { return xs[0]; }',
  'unreachable effects': 'function f() { return true; throw 0; }',
  'compiler suppressions': '// @ts-nocheck\nconst z: string = false;',
  'type references': '/// <reference path="other.ts" />\nconst z = true;',
  'cyclic records': 'interface A { a: A }',
};
for (const [name, source] of Object.entries(unsupported)) {
  test('fails closed on ' + name, () => rejected(source));
}

test('single-variable updates avoid duplicating or deeply nesting the suffix', () => {
  const program = n => translate('function f(x: boolean) { let y = 0n;\n' +
    'if (x) { y += 2n; } else { y -= 1n; }\n'.repeat(n) + 'return y; }');
  assert.ok(program(80).length <= 2.2 * program(40).length);
});

test('array traversal lowers to a fold and record construction preserves the named type', () => {
  const code = translate('interface P { readonly x: bigint } function total(ps: readonly P[]): P { let x = 0n; for (const p of ps) { x += p.x; } return {x}; }');
  assert.match(code, /List.foldl/);
  assert.match(code, /structure «P»/);
});
