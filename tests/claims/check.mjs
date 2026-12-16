// Reviewer-controlled M0 fixture gate. Do not import or execute candidate modules here.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { isDeepStrictEqual } from 'node:util';

export function digest(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

const claimBytes = readFileSync(new URL('claim.json', import.meta.url));
const claim = JSON.parse(claimBytes);
const profileBytes = readFileSync(new URL('../../specs/coverage/profile.json', import.meta.url));
const profile = JSON.parse(profileBytes);

export function validateProfile(record, request) {
  assert.equal(record.schema, 'ProfileRecord/1');
  assert.equal(record.key, 'pure-m0-v1');
  assert.equal(request.schema, 'ClaimRecord/1');
  assert.equal(request.profile, record.key);
  assert.equal(request.anchor, 'js-bytes');
  assert.equal(request.direction, 'S = L');
  assert.equal(request.requestedEvidence, 'js-artifact-translation-proof');
  // The first call scenario is a single ordered chain of prerequisites.
  const ids = ['parse', 'initialize', 'evaluate', 'export', 'bind', 'read', 'boolean', 'negate', 'return', 'call'];
  assert.deepEqual(request.dependencies.rows, ids);
  assert.deepEqual(record.rows.map(row => row.id), ids);
  for (const [index, row] of record.rows.entries()) {
    assert.deepEqual(row.requires, index === 0 ? [] : [ids[index - 1]], row.id);
    assert.equal(row.ceiling, 'comparison', row.id);
  }
}

validateProfile(profile, claim);
assert.equal(digest(profileBytes), claim.dependencies.profileSha256, 'stale profile');
// A changed premise, trust decision or proposition requires a new review.
assert.equal(digest(claimBytes), 'cacb4f48c1127ceafda9b418de94fe4de7bd3d1740872e724d4bab7ea0340f48',
  'unreviewed claim');

// Recognize only the reviewed form (apart from trailing whitespace). This is a
// fixture restriction, not a parser or a claim about general JS semantics.
const allowed = 'export function negate(value) {\n    return !value;\n}';

export function admit({ source, js, entry, args }) {
  if (!isDeepStrictEqual(entry, claim.entry)) return 'stale-claim';
  if (js.trimEnd() !== allowed) return 'language-profile-rejection';
  if (digest(source) !== claim.dependencies.sourceSha256 ||
      digest(js) !== claim.dependencies.moduleSha256) return 'stale-claim';
  if (args.length !== 1 || typeof args[0] !== 'boolean') return 'input-outside-domain';
  return 'admitted';
}

// No M0 evidence channel can carry a translation theorem.
export function claimReport({ elaboration, comparison }) {
  const outcomes = ['passed', 'failed', 'skipped', 'blocked'];
  assert.ok(outcomes.includes(elaboration) && outcomes.includes(comparison), 'invalid check status');
  return {
    claim: claim.id, claimSha256: digest(claimBytes), profile: profile.key,
    requestedEvidence: claim.requestedEvidence, anchor: claim.anchor, direction: claim.direction,
    entry: { ...claim.entry }, assumptions: claim.assumptions.map(a => a.id), observation: [...profile.observation],
    elaboration, comparison, translation: 'blocked', deployment: 'unchecked',
    reason: 'No checked link from the module bytes to the generated definition.',
    theorems: [],
  };
}

export function validateReport(report) {
  assert.deepEqual(report, claimReport(report));
}
