import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { sha256 } from '../baseline/observe.mjs';
import { cases } from '../corpus/inventory.mjs';
import { inspect } from '../corpus/verify-cache.mjs';

// Extend only this development replay. Keep the frozen M0 inventory intact.
const { repository, revision, license, dependencies } = cases.find(c => c.checkLines);
const lock = readFileSync(new URL('bigint-sources.json', import.meta.url));
export const digest = sha256(lock);
assert.equal(digest, '4bbcfee948d59dd0ce125e6e1b1e3de48a191cc657c9f32ff8b55fb2d492a2b4');
export const bigintCases = Object.entries(JSON.parse(lock)).map(([path, sha256]) => {
  const id = repository + '@' + revision + '/' + path;
  return {
    id, repository, revision, original: { path, sha256 }, license, dependencies,
    variants: ['sloppy', 'strict'].map(mode => ({
      id: id + '#whole#' + mode, originalId: id, mode,
    })),
  };
});

export function inspectBigInt(root, bytes) {
  return bigintCases.map(({ original: { path, sha256 } }) => ({
    path, sha256, ...inspect(root, repository, revision, path, sha256, bytes),
  }));
}
