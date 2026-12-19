import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import ts from 'typescript';
import { translate, verify } from './support.mjs';
import { digest } from '../tests/claims/check.mjs';

const read = name => readFileSync(new URL('../' + name, import.meta.url), 'utf8');
const expected = readFileSync(new URL('../tests/claims/Grant.js', import.meta.url));

function emit(source) {
  const result = ts.transpileModule(source, {
    reportDiagnostics: true,
    compilerOptions: {
      strict: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
      newLine: ts.NewLineKind.LineFeed,
    },
  });
  assert.deepEqual(result.diagnostics, []);
  return Buffer.from(result.outputText);
}

// Exercise the actual helper in isolation. The full Quota export list and
// allocation loop are deliberately outside this module grammar.
function grantSource() {
  const file = ts.createSourceFile('Quota.ts', read('examples/Quota.ts'), ts.ScriptTarget.ES2022);
  const matches = file.statements.filter(s => ts.isFunctionDeclaration(s) && s.name?.text === 'grant');
  assert.equal(matches.length, 1);
  const source = matches[0].getText(file) + '\n';
  assert.equal(digest(expected), '8dd2ee2a3d8e2549cde46d6944d0c97f48f664414c60dc9ca4f3d89e083d3772');
  assert.deepEqual(emit(source), expected);
  return source;
}

const huge = (1n << 200n) + 37n;
const inputs = [[-7n, 3n], [7n, -3n], [-7n, -3n], [0n, 0n], [1n, 0n], [0n, 1n],
  [3n, 7n], [7n, 7n], [7n, 3n], [huge, huge - 1n], [huge, huge + 1n], [-huge, 3n]];

// Only the pinned helper and the five fixed operator fixtures below run in Node.
const load = bytes => import('data:text/javascript;base64,' + bytes.toString('base64'));
const byteList = bytes => '[' + bytes.join(',') + ']';

test('isolated Quota.grant agrees with the exact BigInt policy in Node', async () => {
  grantSource();
  const { grant } = await load(expected);
  for (const [x, y] of inputs) {
    const smaller = x < y ? x : y;
    assert.equal(grant(x, y), smaller < 0n ? 0n : smaller);
  }
});

test('all BigInt inputs have the generated grant result in the strict source model', t => {
  const generated = translate(grantSource(), { namespace: 'Grant' });
  const log = verify(t, [
    'import Leaner.Source', generated, read('examples/Quota.lean'),
    'def jsBytes : List UInt8 := ' + byteList(expected),
    read('tests/claims/Grant.lean'),
  ].join('\n'));
  if (log !== null) assert.equal(log.trim(), "'modeled_grant' depends on axioms: [propext, Quot.sound]");
});

test('the byte grammar rejects changed bindings, branches, extra code and malformed bytes', t => {
  const text = expected.toString();
  const changes = [
    text.replace('available, requested', 'requested, available'),
    text.replace('||', '&&'),
    text.replace('return 0n;', 'return requested;'),
    text.replace('? requested : available', '? available : requested'),
    text + 'export {};\n',
  ].map(s => Buffer.from(s));
  changes.push(Buffer.concat([expected, Buffer.from([0xff])]));
  const checks = changes.map(bytes => {
    assert.notDeepEqual(bytes, expected);
    return 'example : parse ' + byteList(bytes) + ' = none := by decide';
  });
  verify(t, ['import Leaner.Source', 'open Leaner.Source.BigInt', 'set_option maxRecDepth 2048',
    ...checks].join('\n'));
});

test('the BigInt small-step runner matches Node arithmetic and zero-divisor exceptions', async t => {
  const checks = ['import Leaner.Source', 'open Leaner.Source.BigInt'];
  for (const [op, token] of Object.entries({ add: '+', sub: '-', mul: '*', div: '/', rem: '%' })) {
    const bytes = emit('export function compute(a: bigint, b: bigint) {\n  return a ' + token + ' b;\n}\n');
    const { compute } = await load(bytes);
    checks.push('example : parse ' + byteList(bytes) + ' = some (.compute .' + op + ') := by decide');
    for (const [x, y] of inputs) {
      let completion;
      try {
        const result = compute(x, y);
        assert.equal(typeof result, 'bigint');
        completion = '.normal (' + result + ')';
      } catch (error) {
        assert.ok(error instanceof RangeError && y === 0n && (op === 'div' || op === 'rem'));
        completion = '.rangeError';
      }
      checks.push('example : (machine (Form.compute .' + op + ').tree).run 12 ' +
        '(.initialize "compute" ⟨' + x + ', ' + y + '⟩) = ' +
        '([.initialized, .resolved "compute", ' + completion + '], .done) := by decide');
    }
  }
  verify(t, checks.join('\n'));
});
