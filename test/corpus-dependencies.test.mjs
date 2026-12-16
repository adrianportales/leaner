import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { checkTest262, review } from './corpus/dependencies.mjs';
import { cases } from './corpus/inventory.mjs';

test('missing and changed files block review without raising coverage', t => {
  const root = mkdtempSync(join(tmpdir(), 'leaner-dependencies-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const report = review(root);
  assert.equal(report.status, 'blocked');
  assert.equal(report.test262, undefined);
  assert.equal(report.execution.status, 'blocked');
  assert.equal(report.execution.upstream.missing, 15);
  const c = cases.find(c => c.options === 'module');
  const dir = join(root, c.repository, c.revision);
  mkdirSync(dir, { recursive: true });
  writeFileSync(join(dir, c.license.path), 'changed');
  const mismatch = review(root);
  assert.equal(mismatch.status, 'failed');
  assert.equal(mismatch.test262, undefined);
  assert.deepEqual(mismatch.execution, report.execution);
});

test('division check numbers and source positions agree with the reviewed seed', () => {
  const c = cases.find(c => c.clause === '11.5.2_A4_T4');
  const lines = ['/*---', 'es5id: 11.5.2_A4_T4', '---*/'];
  for (const [i, n] of [12, 17, 22, 27].entries()) lines[n - 1] = '//CHECK#' + (i + 1);
  const check = () => checkTest262(c, new Map([[c.original.path, lines.join('\n')]]));
  assert.deepEqual(check().modes, ['sloppy', 'strict']);
  lines[16] = '//CHECK#1';
  assert.throws(check);
  lines[16] = '//CHECK#2';
  lines.unshift('');
  assert.throws(check);
});

test('the resolution negative requires both module edges and no evaluation', () => {
  const c = cases.find(c => c.options === 'module');
  const fixture = c.dependencies.at(-1).path;
  const source = '/*---\nesid: sec-moduledeclarationinstantiation\nnegative:\n  phase: resolution\n' +
    "  type: SyntaxError\nflags: [module]\n---*/\n$DONOTEVALUATE();\nexport { x } from './instn-iee-err-circular_FIXTURE.js';";
  const reverse = "export { x } from './instn-iee-err-circular.js';";
  const check = (text, back = reverse) => checkTest262(c, new Map([[c.original.path, text], [fixture, back]]));
  assert.deepEqual(check(source).modes, ['module']);
  assert.throws(() => check(source, ''));
  for (const token of ['resolution', 'SyntaxError', '[module]', '$DONOTEVALUATE();', '_FIXTURE']) {
    assert.throws(() => check(source.replace(token, 'changed')), token);
  }
});

test('the async case requires both modes, ordered harness and the completion signal', () => {
  const c = cases.find(c => c.options === 'async');
  const source = '/*---\nes6id: 25.4.4.5\nflags: [async]\n---*/\n$DONE();';
  const check = (item, text = source) => checkTest262(item, new Map([[item.original.path, text]]));
  assert.deepEqual(check(c).modes, ['sloppy', 'strict']);
  assert.throws(() => check({ ...c, variants: c.variants.slice(1) }));
  assert.throws(() => check({ ...c, dependencies: c.dependencies.slice(0, 2) }));
  assert.throws(() => check({ ...c, dependencies: [...c.dependencies].reverse() }));
  assert.throws(() => check(c, source.replace('[async]', '[onlyStrict]')));
  assert.throws(() => check(c, source.replace('$DONE();', '')));
  assert.throws(() => check(c, source.replace('---*/', 'includes: [extra.js]\n---*/')));
});
