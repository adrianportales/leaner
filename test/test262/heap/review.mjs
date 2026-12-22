// Compare saved observations with a freshly selected archive. Never execute a
// program or open a path named by the report. Output hashes remain observations.
import assert from 'node:assert/strict';
import { lstatSync, readFileSync } from 'node:fs';
import { sha256 } from '../../baseline/observe.mjs';
import { limits } from './replay.mjs';
import { controlInputs, counts, modes, prepareVariant } from './script-inputs.mjs';

const digest = value => assert.match(value, /^[0-9a-f]{64}$/);

function syntaxEvidence(result, positive) {
  if (positive) {
    digest(result.generatedSha256);
    return { generatedSha256: result.generatedSha256 };
  }
  const d = result.diagnostic;
  assert.equal(d?.code, 'JS_SYNTAX');
  assert.equal(d.fileName, 'stdin.js');
  assert.ok(typeof d.message === 'string' && d.message.length > 0);
  for (const n of [d.line, d.column]) assert.ok(Number.isSafeInteger(n) && n > 0);
  return { diagnostic: d };
}

// Reconstruct the expected sequence of observations, including group boundaries.
// Compilation failures have no Lean batch slot. Shared controls need equality.
function checkBatch(expected, actual, { isolated, control = false }) {
  let index = 0, batchSha256;
  for (const [i, wanted] of expected.entries()) {
    const result = actual[i];
    assert.ok(result, 'missing ' + (wanted.path ?? wanted.name));
    if (!control && result.status !== 'passed') {
      assert.equal(typeof result.status, 'string');
      assert.ok(Object.hasOwn(counts(), result.status));
      assert.ok(typeof result.reason === 'string' && result.reason.length > 0);
      wanted.status = result.status;
      wanted.reason = result.reason;
    }
    const syntax = control ? wanted.phase === 'syntax' : Boolean(wanted.negative);
    if (syntax) {
      if (wanted.status === 'passed') {
        Object.assign(wanted, syntaxEvidence(result, wanted.name === 'valid syntax'));
      }
    } else if (wanted.status === 'passed' || result.batchSha256 !== undefined) {
      digest(result.generatedSha256);
      digest(result.batchSha256);
      batchSha256 ??= result.batchSha256;
      Object.assign(wanted, { generatedSha256: result.generatedSha256, batchSha256, index });
      if (!isolated) {
        const shared = result.sharedFunctions;
        assert.ok(Number.isSafeInteger(shared) && shared >= 0 && (index > 0 || shared === 0));
        wanted.sharedFunctions = shared;
        if (control && shared) wanted.checkedEquality = true;
      }
      index++;
    } else if (result.generatedSha256 !== undefined) {
      // The CLI may have produced bytes with a wrong header.
      assert.equal(wanted.status, 'failed');
      digest(result.generatedSha256);
      wanted.generatedSha256 = result.generatedSha256;
    }
    assert.deepEqual(result, wanted, (wanted.path ?? wanted.name) + ' (' + wanted.variant + ')');
  }
}

export function review(files, plan, isolated, bytes) {
  const report = JSON.parse(bytes);
  assert.ok(bytes.equals(Buffer.from(JSON.stringify(report, null, 2) + '\n')), 'expected unmodified report encoding');
  const { rows, ...metadata } = plan;
  const { results, controls, completeFiles, counts: total, syntax, runtime, ...header } = report;
  const batchSize = isolated ? 1 : 6;
  assert.deepEqual(header, { ...metadata, limits, batchSize }, 'wrong selection, host or limits');
  assert.ok(Array.isArray(controls) && Array.isArray(results));
  assert.equal(results.length, plan.variants);
  const clock = plan.host?.clock !== undefined;
  let nextControl = 0, nextResult = 0;
  for (const phase of ['syntax', 'runtime']) {
    for (const variant of ['module', 'strict', 'sloppy']) {
      const subset = rows.filter(row => Boolean(row.negative) === (phase === 'syntax') &&
        modes(row).includes(variant));
      if (!subset.length) continue;
      const checks = controlInputs(files, phase, variant, clock).map(({ name, expected, input }) => ({
        phase, variant, name, ...(expected ? { expected } : {}), status: 'passed', inputSha256: sha256(input),
      }));
      for (let i = 0; i < checks.length; i += batchSize) {
        const chunk = checks.slice(i, i + batchSize);
        checkBatch(chunk, controls.slice(nextControl, nextControl + chunk.length), { isolated, control: true });
        nextControl += chunk.length;
      }
      const groups = phase === 'syntax' ? [subset] : Map.groupBy(subset, row => row.includes.join(',')).values();
      for (const group of groups) {
        for (let i = 0; i < group.length; i += batchSize) {
          const expected = group.slice(i, i + batchSize).map(row => ({
            ...row, variant, status: 'passed', inputSha256: sha256(prepareVariant(files, row, variant).input),
          }));
          checkBatch(expected, results.slice(nextResult, nextResult + expected.length), { isolated });
          nextResult += expected.length;
        }
      }
    }
  }
  assert.equal(nextControl, controls.length, 'extra controls');
  assert.equal(nextResult, results.length, 'wrong number of variants');
  const tally = { total: counts(), runtime: counts(), syntax: counts() };
  const outstanding = [];
  const identities = [];
  for (const row of results) {
    const { path, variant, status, reason } = row;
    tally.total[status]++;
    tally[row.negative ? 'syntax' : 'runtime'][status]++;
    if (status !== 'passed') outstanding.push({ path, variant, status, reason });
    identities.push([path, variant, row.sha256, row.inputSha256, row.generatedSha256, row.diagnostic]);
  }
  const incomplete = new Set(outstanding.map(row => row.path));
  assert.equal(completeFiles, rows.length - incomplete.size);
  assert.deepEqual({ total, runtime, syntax }, tally, 'incorrect outcome totals');
  return {
    kind: 'Test262GoalReview', version: 1, reportSha256: sha256(bytes),
    archiveSha256: plan.archiveSha256, selectionSha256: plan.selectionSha256,
    casesSha256: sha256(JSON.stringify(identities)), host: plan.host, batchSize,
    selected: rows.length, variants: nextResult, controls: nextControl, completeFiles,
    counts: total, runtime, syntax, outstanding, allPassed: outstanding.length === 0,
  };
}

export function reviewFile(files, plan, isolated, path) {
  try {
    const stat = lstatSync(path);
    assert.ok(stat.isFile() && stat.size <= 16 * 1024 ** 2, 'expected a regular report up to 16 MiB');
    const result = review(files, plan, isolated, readFileSync(path));
    console.log(JSON.stringify(result, null, 2));
    return result.allPassed ? 0 : 1;
  } catch (error) {
    console.log(JSON.stringify({
      kind: 'Test262GoalReview', version: 1, executed: 0,
      status: error.code === 'ENOENT' ? 'blocked' : 'failed', reason: error.message.slice(0, 500),
    }));
    return 1;
  }
}
