// Only parse the pinned assertion forms. Never execute files in the cache.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { inspect } from '../corpus/verify-cache.mjs';
import { bigintCases, inspectBigInt } from './bigint-selection.mjs';

const [cache, mode] = process.argv.slice(2);
assert.ok(cache && (!mode || mode === '--write'), 'usage: node test/test262/extract-bigint.mjs CACHE [--write]');
const bytes = new Map();
const root = resolve(cache);
const { repository, revision, license } = bigintCases[0];
assert.equal(inspect(root, repository, revision, license.path, license.sha256, bytes).status, 'verified');
const notices = new Set();
const groups = [];
let count = 0;
for (const { path, sha256, status } of inspectBigInt(root, bytes)) {
  assert.equal(status, 'verified', path);
  const text = bytes.get(sha256).toString('utf8');
  notices.add(text.split('\n')[0]);
  const body = text.split('---*/')[1];
  const rows = [];
  const pattern = /assert\.sameValue\(\s*([^,]+),\s*([^,]+),\s*'[^']*'\s*\);|assert\.throws\(RangeError, function\(\) \{\s*([^;]+);\s*\}, '[^']*'\);/g;
  const rest = body.replace(pattern, (_, expr, value, throws) => {
    const [left, op, right, ...extra] = (expr ?? throws).split(' ');
    assert.deepEqual(extra, []);
    assert.match(op, /^(\+|-|\*{1,2}|\/|%|[<>]=?)$/);
    for (const token of [left, right]) {
      assert.match(token, /^(?:\(-1n\)|-?(?:(?:0x[A-Fa-f0-9]+|\d+)n|\d+(?:\.\d+)?|Number\.(?:MIN|MAX)_VALUE|NaN|Infinity))$/);
    }
    if (value) assert.match(value, /^(?:true|false|-?(?:0x[A-Fa-f0-9]+|\d+)n)$/);
    rows.push([left, op, right, value ?? 'RangeError']);
    return '';
  });
  assert.equal(rest.trim(), '', path);
  assert.ok(rows.length);
  count += rows.length;
  groups.push('  "' + path + '": [\n    ' + rows.map(r => JSON.stringify(r)).join(',\n    ') + '\n  ]');
}
assert.equal(count, 1450);
const notice = readFileSync(new URL('NOTICE.txt', import.meta.url), 'utf8');
for (const line of notices) assert.ok(notice.includes(line));
assert.ok(notice.endsWith(bytes.get(license.sha256).toString('utf8').replace(/[ \t]+$/gm, '').trimEnd() + '\n'));
const snapshot = '{\n' + groups.join(',\n') + '\n}\n';
const file = new URL('bigint.json', import.meta.url);
if (mode === '--write') writeFileSync(file, snapshot);
else assert.equal(readFileSync(file, 'utf8'), snapshot, 'stale Test262 BigInt fixture');
console.log((mode ? 'Extracted ' : 'Verified ') + count + ' assertions from ' + groups.length + ' files at ' + repository + '@' + revision);
