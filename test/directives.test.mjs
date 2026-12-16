import assert from 'node:assert/strict';
import test from 'node:test';
import { compile } from './support.mjs';

function directive(source) {
  const result = compile(source);
  assert.equal(result.ok, false, source);
  const [diagnostic] = result.diagnostics;
  assert.equal(diagnostic.code, 'L101', source);
  return diagnostic;
}

test('multiline directives cannot hide TypeScript errors', () => {
  for (const comment of [
    '/* rationale\n * @ts-ignore */',
    '/* rationale\n\ufeff * @ts-ignore */',
    '/* rationale\r\n\t@ts-expect-error */',
    '/* rationale\u2028*** @ts-ignore: reason */',
    '// @ts-ignoreWithoutWhitespace',
    '/// @TS-NOCHECK: temporary',
  ]) {
    const text = comment + '\nconst invalid: string = false;';
    const { line, column } = directive(text);
    assert.equal(line, comment.split(/\r\n|\n|\u2028/).length, comment);
    assert.equal(column, 1, comment);
  }
});

test('directive-like string data and documentation remain ordinary text', () => {
  const source = [
    'const a = "// @ts-ignore";',
    "const b = '/* @ts-expect-error */';",
    'const c = `/// <reference path="unused.ts" />`;',
    'const d = "\\"// @ts-nocheck";',
    '// Users can write // @ts-ignore inside string literals.',
  ].join('\n');
  const result = compile(source);
  assert.ok(result.ok, JSON.stringify(result.diagnostics));
});

test('a diagnostic points to the actual directive after a lookalike string', () => {
  const prefix = '  const mark = "🚀";  ';
  const source = 'const text = "// @ts-ignore";\n' + prefix + '// @ts-ignore\nconst a: string = 0;';
  const { line, column } = directive(source);
  assert.equal(line, 2);
  assert.equal(column, prefix.length + 1); // UTF-16 counts the emoji as two code units.
});

test('triple slash references to bundled or external types remain unsupported', () => {
  for (const ref of ['types="node"', 'lib="es5"', 'path="file.ts"', 'no-default-lib="true"']) {
    const source = `/// <reference ${ref} />\nconst flag = true;`;
    directive(source);
  }
});
