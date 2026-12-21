import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstatSync, readFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { inventory } from './inventory.mjs';
import sources from './sources.json' with { type: 'json' };

// The caller supplies a stable, read-only tree. Reject links at the cache
// root and below it. These checks cannot prevent concurrent path substitution.
export function inspect(root, repository, revision, path, expected, verifiedBytes) {
  const parts = [...repository.split('/'), revision, ...path.split('/')];
  for (const part of parts) assert.match(part, /^[a-zA-Z0-9_-][a-zA-Z0-9_.-]*$/);
  assert.match(revision, /^[a-f0-9]{40}$/);
  assert.match(expected, /^[a-f0-9]{64}$/);
  try {
    let file = root;
    for (const part of parts) {
      if (!lstatSync(file).isDirectory()) return { status: 'invalid-directory' };
      file = join(file, part);
    }
    const stat = lstatSync(file);
    if (!stat.isFile() || stat.nlink !== 1) return { status: 'invalid-file' };
    if (stat.size > 1024 ** 2) return { status: 'oversize' };
    const bytes = readFileSync(file);
    const actualSha256 = createHash('sha256').update(bytes).digest('hex');
    // Let the offline review inspect the exact bytes we hashed without reopening paths.
    if (actualSha256 === expected) verifiedBytes?.set(expected, bytes);
    return {
      status: actualSha256 === expected ? 'verified' : 'mismatch',
      actualSha256, bytes: bytes.length,
    };
  } catch (error) {
    return { status: error.code === 'ENOENT' ? 'missing' : 'unreadable' };
  }
}

export function verifyCache(root, verifiedBytes) {
  const files = Object.values(sources).flatMap(({ repository, revision, files }) =>
    Object.entries(files).map(([path, sha256]) => ({
      repository, revision, path, sha256, ...inspect(root, repository, revision, path, sha256, verifiedBytes),
    })));
  const total = files.length;
  assert.ok(total > 0, 'empty source lock');
  const cases = inventory.cases.map(c => {
    const unverified = [];
    for (const { path, sha256 } of [c.original, c.license, ...c.dependencies]) {
      const file = files.find(f => f.repository === c.repository && f.revision === c.revision && f.path === path);
      assert.ok(file && file.sha256 === sha256, 'missing or inconsistent pin for ' + path);
      if (file.status !== 'verified') unverified.push(path);
    }
    return {
      id: c.id, notice: c.notice, license: c.license.path,
      dependencies: c.dependencies.map(d => d.path), unverified,
    };
  });
  const verified = files.filter(f => f.status === 'verified').length;
  const missing = files.filter(f => f.status === 'missing').length;
  const failed = total - verified - missing;
  return {
    kind: 'CorpusCacheReport', version: 1, selectionSha256: inventory.digest,
    status: failed ? 'failed' : missing ? 'blocked' : 'verified',
    counts: { total, verified, missing, failed }, files, cases,
    execution: { status: inventory.status, upstream: inventory.upstream },
  };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 3 || !process.argv[2]) {
    console.error('Usage: node test/corpus/verify-cache.mjs <cache-directory>');
    process.exitCode = 2;
  } else {
    const report = verifyCache(resolve(process.argv[2]));
    console.log(JSON.stringify(report, null, 2));
    if (report.status !== 'verified') process.exitCode = 1;
  }
}
