import assert from 'node:assert/strict';
import { mkdtempSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { compare, compareProject, runCompiler, validateReference } from './corpus/typescript-controls.mjs';

test('missing upstream inputs block comparison before starting a compiler', t => {
  const root = mkdtempSync(join(tmpdir(), 'leaner-ts-controls-'));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const report = compare(root);
  assert.equal(report.status, 'blocked');
  assert.equal(report.execution.upstream.passed, 0);
  assert.deepEqual(report.references, []);
  assert.deepEqual(report.projects, []);
});

test('compiler analysis admits only the three pinned virtual units or the fixed synthetic probe', () => {
  assert.throws(() => runCompiler('reference', { 'other.ts': 'throw 1;' }), /worker/);
  assert.throws(() => runCompiler('reference', {
    'preserveConstEnums.ts': 'throw 1;', 'constEnumErrors.ts': '', 'constEnums.ts': '',
  }), /worker/);
});

test('independent compiler observations reject changed JS and shifted diagnostic spans', () => {
  const { rows } = runCompiler('reference', null);
  assert.equal(rows.length, 3);
  const [preserve, error, erased] = rows;
  assert.equal(preserve.diagnostics.length, 0);
  assert.equal(erased.diagnostics.length, 0);
  assert.equal(error.diagnostics.length, 1);
  assert.equal(error.diagnostics[0].code, 2304);
  const jsSeed = { unit: preserve.unit, javascript: preserve.writes[0] };
  const errors = { unit: error.unit, diagnostics: error.errors };
  validateReference(jsSeed, preserve);
  validateReference(errors, error);
  const altered = structuredClone(preserve);
  altered.writes[0].sha256 = '0'.repeat(64);
  assert.throws(() => validateReference(jsSeed, altered));
  const policy = structuredClone(preserve);
  policy.options.preserveConstEnums = false;
  assert.throws(() => validateReference(jsSeed, policy));
  const hidden = structuredClone(error);
  delete hidden.diagnostics[0].messageSha256;
  assert.throws(() => validateReference(errors, hidden));
  const shifted = structuredClone(error);
  shifted.errors.spans[0].start++;
  assert.throws(() => validateReference(errors, shifted));
  const missing = structuredClone(error);
  missing.diagnostics.length = 0;
  assert.throws(() => validateReference(errors, missing));
});

test('project comparison covers all ordered outputs, diagnostics, request identities and denied emit', () => {
  const stock = runCompiler('stock', null);
  const project = runCompiler('project', null);
  const rows = compareProject(stock, project);
  assert.equal(rows.length, 5);
  const [preserved, erased, errors, denied] = rows;
  assert.equal(preserved.writes.length, 4);
  assert.notEqual(preserved.request, erased.request);
  assert.ok(errors.blockers.includes('diagnostics'));
  assert.equal(errors.emitSkipped, false);
  assert.equal(denied.emitSkipped, true);
  assert.deepEqual(denied.writes, []);
  assert.deepEqual(rows[4].diagnostics.map(d => d.code), [2366]);
  assert.deepEqual(stock.nullCheckControl.diagnostics, []);
  assert.deepEqual(stock.nullCheckControl.writes, rows[4].writes);
  const incomplete = structuredClone(stock);
  const incompleteCapture = structuredClone(project);
  incomplete.rows[0].writes.shift();
  incompleteCapture.rows[0].writes.shift();
  assert.throws(() => compareProject(incomplete, incompleteCapture));
  const changed = structuredClone(stock);
  changed.nullCheckControl.options.strict = false;
  assert.throws(() => compareProject(changed, project));
  for (const mutate of [
    r => r.rows.pop(),
    r => r.rows[0].writes.reverse(),
    r => r.rows[0].options.strict = false,
    r => r.rows[0].blockers.push('unchecked'),
    r => r.rows[0].writes[0].sha256 = '0'.repeat(64),
    r => r.rows[1].request = r.rows[0].request,
    r => r.rows[2].diagnostics[0].code++,
    r => r.rows[3].emitSkipped = false,
    r => r.rows[3].blockers = [],
    r => r.rows[4].unit.sha256 = '0'.repeat(64),
  ]) {
    const altered = structuredClone(project);
    mutate(altered);
    assert.throws(() => compareProject(stock, altered), String(mutate));
  }
});
