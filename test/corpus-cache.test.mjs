import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import {
  copyFileSync, cpSync, existsSync, linkSync, mkdirSync, mkdtempSync, readFileSync, rmSync,
  symlinkSync, writeFileSync,
} from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { test } from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { inventory } from './corpus/inventory.mjs';
import sources from './corpus/sources.json' with { type: 'json' };

const script = fileURLToPath(new URL('./corpus/verify-cache.mjs', import.meta.url));
const sha256 = bytes => createHash('sha256').update(bytes).digest('hex');
const file = (root, suite, path) => join(root, suite.repository, suite.revision, path);

function scratch(t) {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-cache-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return dir;
}

function check(root, exit, verifier = script, args = []) {
  const result = spawnSync(process.execPath, [...args, verifier, root], { encoding: 'utf8', windowsHide: true });
  assert.equal(result.status, exit, result.stderr);
  assert.equal(result.stderr, '');
  assert.equal(result.stdout.includes('leaner-cache-'), false);
  return JSON.parse(result.stdout);
}

test('an absent corpus reports the entire selection and leaves the cache absent', t => {
  const root = join(scratch(t), 'absent');
  const report = check(root, 1);
  assert.equal(existsSync(root), false);
  assert.equal(report.selectionSha256, inventory.digest);
  assert.equal(report.status, 'blocked');
  assert.deepEqual(report.counts, { total: 24, verified: 0, missing: 24, failed: 0 });
  assert.deepEqual(report.files, Object.values(sources).flatMap(({ repository, revision, files }) =>
    Object.entries(files).map(([path, sha256]) => ({ repository, revision, path, sha256, status: 'missing' }))));
  assert.deepEqual(report.cases, inventory.cases.map(c => ({
    id: c.id, notice: c.notice, license: c.license.path, dependencies: c.dependencies.map(d => d.path),
    unverified: [c.original.path, c.license.path, ...c.dependencies.map(d => d.path)],
  })));
});

test('a complete synthetic cache verifies exact bytes without executing cases or raising coverage', t => {
  // Use a separate copy of the verifier with synthetic pins. The product CLI
  // must always read its own lock, even when the cache contains a replacement.
  const dir = scratch(t);
  const verifier = join(dir, 'verify-cache.mjs');
  copyFileSync(script, verifier);
  copyFileSync(join(dirname(script), 'inventory.mjs'), join(dir, 'inventory.mjs'));
  const pins = structuredClone(sources);
  const root = join(dir, 'cache');
  const marker = join(dir, 'executed');
  const bytes = Buffer.from('\ufeffrequire("node:fs").writeFileSync(' + JSON.stringify(marker) + ', "ran")\r\n');
  for (const suite of Object.values(pins)) {
    for (const path of Object.keys(suite.files)) {
      suite.files[path] = sha256(bytes);
      const target = file(root, suite, path);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, bytes);
    }
  }
  for (const base of [dir, root]) writeFileSync(join(base, 'sources.json'), JSON.stringify(pins));
  const report = check(root, 0, verifier);
  assert.equal(report.status, 'verified');
  assert.deepEqual(report.counts, { total: 24, verified: 24, missing: 0, failed: 0 });
  assert.ok(report.files.every(f => f.actualSha256 === sha256(bytes) && f.bytes === bytes.length));
  assert.ok(report.cases.every(c => c.unverified.length === 0));
  assert.equal(report.execution.status, 'blocked');
  assert.deepEqual(report.execution.upstream, inventory.upstream);
  const review = join(dir, 'dependencies.mjs');
  copyFileSync(join(dirname(script), 'dependencies.mjs'), review);
  const staleReview = check(root, 1, review);
  assert.equal(staleReview.status, 'failed');
  assert.match(staleReview.error, /Changed selection/);
  assert.equal(staleReview.test262, undefined);
  assert.equal(existsSync(marker), false);
  assert.equal(check(root, 1).counts.failed, 24);
  const harness = file(root, pins.Test262, 'harness/assert.js');
  writeFileSync(harness, bytes.toString().replace('\r\n', '\n'));
  const stale = check(root, 1, verifier);
  assert.deepEqual(stale.counts, { total: 24, verified: 23, missing: 0, failed: 1 });
  assert.equal(stale.files.find(f => f.path === 'harness/assert.js').status, 'mismatch');
  assert.equal(stale.cases.filter(c => c.unverified.includes('harness/assert.js')).length, 6);
  assert.deepEqual(readFileSync(file(root, pins.Node, 'LICENSE')), bytes);
  rmSync(file(root, pins.Node, 'LICENSE'));
  const mixed = check(root, 1, verifier);
  assert.equal(mixed.status, 'failed');
  assert.deepEqual(mixed.counts, { total: 24, verified: 22, missing: 1, failed: 1 });
  assert.deepEqual(mixed.cases.find(c => c.id.startsWith('nodejs/')).unverified, ['LICENSE']);
});

test('malformed cache entries remain distinct from missing inputs', t => {
  const root = scratch(t);
  const license = file(root, sources.TS, 'LICENSE.txt');
  mkdirSync(license, { recursive: true });
  const host = file(root, sources.Node, 'LICENSE');
  mkdirSync(dirname(host), { recursive: true });
  writeFileSync(host, Buffer.alloc(1024 ** 2 + 1));
  writeFileSync(join(root, 'tc39'), 'expected a directory');
  const report = check(root, 1);
  assert.deepEqual(check(root, 1), report);
  assert.equal(report.status, 'failed');
  assert.deepEqual(report.counts, { total: 24, verified: 0, missing: 10, failed: 14 });
  for (const f of report.files) {
    assert.equal(f.actualSha256, undefined);
    if (f.repository === 'tc39/test262') assert.equal(f.status, 'invalid-directory');
    else if (f.path === 'LICENSE') assert.equal(f.status, 'oversize');
    else if (f.path === 'LICENSE.txt') assert.equal(f.status, 'invalid-file');
    else assert.equal(f.status, 'missing');
  }
});

test('a denied cache read cannot be mistaken for an absent file', t => {
  const report = check(scratch(t), 1, script, ['--permission', '--allow-fs-read=' + dirname(script)]);
  assert.deepEqual(report.counts, { total: 24, verified: 0, missing: 0, failed: 24 });
  assert.ok(report.files.every(f => f.status === 'unreadable'));
});

test('the cache rejects hard links, file symlinks and linked directories before hashing', t => {
  const dir = scratch(t);
  const root = join(dir, 'cache');
  const simulated = {};
  function link(target, path, type) {
    mkdirSync(dirname(path), { recursive: true });
    try {
      if (type === 'hard') linkSync(target, path);
      else symlinkSync(target, path, type);
    } catch (error) {
      if (process.platform !== 'win32' || !['EPERM', 'EACCES'].includes(error.code)) throw error;
      t.diagnostic(type + ' link creation denied (' + error.code + '). Testing synthetic metadata.');
      cpSync(target, path, { recursive: true });
      simulated[path] = type;
    }
  }

  const outside = join(dir, 'outside');
  const canary = file(outside, sources.Test262, 'LICENSE');
  mkdirSync(dirname(canary), { recursive: true });
  writeFileSync(canary, 'private');
  // Keep the symlink target singly linked so an accidental stat() could
  // never reject it just because of the hard-link count.
  const original = join(outside, 'original');
  writeFileSync(original, 'private');
  link(original, file(root, sources.TS, 'LICENSE.txt'), 'hard');
  link(canary, file(root, sources.Node, 'LICENSE'), 'file');
  link(join(outside, 'tc39'), join(root, 'tc39'), process.platform === 'win32' ? 'junction' : 'dir');

  // Restricted Windows workers may deny each operation independently. Override
  // only the denied entries in lstat, leaving ordinary files underneath so
  // following a link with stat instead of lstat still fails this test.
  const args = [];
  if (Object.keys(simulated).length) {
    const preload = join(dir, 'link-metadata.mjs');
    writeFileSync(preload, `
      import fs from 'node:fs';
      import { syncBuiltinESMExports } from 'node:module';
      const entries = ${JSON.stringify(simulated)};
      const { lstatSync } = fs;
      fs.lstatSync = (path, ...args) => {
        const stat = lstatSync(path, ...args);
        if (entries[path] === 'hard') stat.nlink = 2;
        else if (entries[path]) stat.mode = fs.constants.S_IFLNK;
        return stat;
      };
      syncBuiltinESMExports();
    `);
    args.push('--import', pathToFileURL(preload).href);
  }

  const report = check(root, 1, script, args);
  assert.deepEqual(report.counts, { total: 24, verified: 0, missing: 10, failed: 14 });
  for (const f of report.files) {
    assert.equal(f.actualSha256, undefined);
    if (f.repository === sources.Test262.repository) assert.equal(f.status, 'invalid-directory');
    else if (f.path.startsWith('LICENSE')) assert.equal(f.status, 'invalid-file');
    else assert.equal(f.status, 'missing');
  }
});
