import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import test from 'node:test';
import { inventory } from './corpus/inventory.mjs';
import { inspectSeed, review } from './corpus/typescript-baselines.mjs';

const hash = text => createHash('sha256').update(text).digest('hex');
const wrapper = (name, unit, output) =>
  '//// [tests/cases/compiler/' + name + '.ts] ////\r\n\r\n//// [' + name + '.ts]\r\n' +
  unit + '\r\n\r\n//// [' + name + '.js]\r\n' + output;

test('static review separates runner directives, LF units and complete CRLF output', () => {
  const name = 'preserveConstEnums';
  const unit = 'const enum Shape {\n  Round = 1, Other = Round\n}';
  const raw = '// @preserveConstEnums: true\r\n' + unit.replaceAll('\n', '\r\n');
  const output = '    Shape[Shape["Round"] = 1] = "Round";\r\n' +
    '    Shape[Shape["Other"] = 1] = "Other";\r\n';
  const baseline = wrapper(name, unit, output);
  assert.deepEqual(inspectSeed(name, raw, baseline), {
    unit: { path: name + '.ts', bytes: unit.length, sha256: hash(unit) },
    javascript: { path: name + '.js', bytes: output.length, sha256: hash(output), reverseKeyOneWrites: 2 },
  });
  for (const input of [raw.replace('true', 'false'), raw.replace('const enum', '// @x: y\r\nconst enum'),
    raw.replace('\r\n', '\n')]) {
    assert.throws(() => inspectSeed(name, input, baseline));
  }
  for (const changed of [
    baseline.replace('compiler/', ''), baseline.replace(unit, unit + '\n'),
    baseline.replace('.js]', '.ts]'), baseline.replace(output, ''), baseline.trimEnd(),
    baseline + '//// [extra.js]\r\n', baseline.replace(output, output.replace('\r\n', '\n')),
  ]) {
    assert.throws(() => inspectSeed(name, raw, changed));
  }
});

test('static review retains a final source LF and counts inlined cases and escaped terminators', () => {
  const source = 'const enum Color { Red }\r\n';
  const output = '    case 0 /* Color.Red */:\r\n    case 1 /* Tag["*_/"] */:\r\n';
  const name = 'constEnums';
  const unit = 'const enum Color { Red }\n';
  const result = inspectSeed(name, source, wrapper(name, unit, output));
  assert.equal(result.javascript.inlinedCases, 2);
  assert.equal(result.javascript.escapedTerminators, 1);
  assert.throws(() => inspectSeed(name, source, wrapper(name, unit.trimEnd(), output)));
});

test('summary, annotations and virtual UTF-16 locations must all agree', () => {
  const raw = '// @lib: es5\r\n// mark\r\n🚀abc';
  const text = [
    'constEnumErrors.ts(2,3): error TS1001: first',
    'constEnumErrors.ts(2,4): error TS1002: second', '', '',
    '==== constEnumErrors.ts (2 errors) ====',
    '    // mark', '    🚀abc',
    '      ~~', '!!! error TS1001: first',
    '       ~', '!!! error TS1002: second',
  ].join('\r\n');
  const parse = baseline => inspectSeed('constEnumErrors', raw, baseline);
  const report = parse(text);
  assert.deepEqual(report.diagnostics.spans, [
    { row: 2, col: 3, code: 1001, start: 10, length: 2 },
    { row: 2, col: 4, code: 1002, start: 11, length: 1 },
  ]);
  assert.equal(JSON.stringify(report).includes('first'), false);
  assert.throws(() => inspectSeed('constEnumErrors', raw.replace('es5', 'dom'), text));
  for (const changed of [
    text.replace('(2,3)', '(1,3)'), text.replace('(2,4)', '(2,3)'),
    text.replace('TS1001', 'TS1002'), text.replace('error', 'warning'),
    text.replace('2 errors', '1 errors'), text.replace('second', 'other'),
    text.replace('~~', '~~~~'), text.replace('🚀abc', 'abcd'), text + '\r\n',
    text.slice(0, text.lastIndexOf('\r\n')),
  ]) {
    assert.throws(() => parse(changed));
  }
});

test('missing or altered cache bytes prevent inspection and leave all upstream variants blocked', t => {
  const root = mkdtempSync(join(tmpdir(), 'leaner-enums-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const missing = review(root);
  assert.equal(missing.status, 'blocked');
  const c = inventory.cases.find(c => c.clause === 'SU-04');
  const file = join(root, c.repository, c.revision, c.original.path);
  mkdirSync(dirname(file), { recursive: true });
  writeFileSync(file, 'changed');
  const mismatch = review(root);
  assert.equal(mismatch.status, 'failed');
  for (const report of [missing, mismatch]) {
    assert.equal(report.seeds, undefined);
    assert.equal(report.execution.status, 'blocked');
    assert.deepEqual(report.execution.upstream, inventory.upstream);
  }
});
