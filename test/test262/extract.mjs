// Only the four W03 division files, checked by digest. Never evaluate cached
// text here. Keep the expression spelling, including unary signs and grouping.
import assert from 'node:assert/strict';
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { cases } from '../corpus/inventory.mjs';
import { verifyCache } from '../corpus/verify-cache.mjs';

const [cache, mode] = process.argv.slice(2);
assert.ok(cache && (!mode || mode === '--write'), 'usage: node test/test262/extract.mjs CACHE [--write]');
const files = new Map();
verifyCache(resolve(cache), files);
function get({ path, sha256 }) {
  assert.ok(files.has(sha256), 'missing or unverified Test262 input: ' + path);
  return files.get(sha256).toString('utf8');
}

const division = cases.filter(c => c.checkLines);
assert.equal(division.length, 4);
const rows = [];
for (const c of division) {
  const lines = get(c.original).split('\n');
  const group = c.clause.split('_').at(-1);
  assert.equal(lines.filter(line => line.startsWith('//CHECK#')).length, c.checkLines.length);
  for (const [index, line] of c.checkLines.entries()) {
    const id = group + '_' + (index + 1);
    assert.equal(lines[line - 1], '//CHECK#' + (index + 1));
    const condition = lines[line].match(/^if \((.+) (!==|===) (.+)\) \{$/);
    assert.ok(condition, id);
    const [, left, operator, right] = condition;
    if (operator === '===') {
      // T9 #5 throws if the two different associations produce equal numbers.
      assert.equal(id, 'T9_5');
      rows.push([id, left, 'nested-left'], [id + '_rhs', right, 'nested-right']);
    } else if (right === 'true') {
      const nan = left.match(/^isNaN\((.+)\)$/);
      assert.ok(nan, id);
      rows.push([id, nan[1], 'NaN']);
    } else {
      rows.push([id, left, right]);
    }
    if (lines[line + 2] === '} else {') {
      const reciprocal = lines[line + 3].match(/^  if \((.+) !== (Number\.\w+_INFINITY)\) \{$/);
      assert.ok(reciprocal, id);
      assert.equal(reciprocal[1], '1 / (' + left + ')');
      rows.push([id + '_reciprocal', reciprocal[1], reciprocal[2]]);
    }
  }
}
assert.equal(rows.length, 32);
const notice = '// Copyright 2009 the Sputnik authors.  All rights reserved.\n\n' +
  get(division[0].license).replace(/[ \t]+$/gm, '').trimEnd() + '\n';
const data = '[\n' + rows.map(r => '  ' + JSON.stringify(r)).join(',\n') + '\n]\n';
for (const [name, text] of [['division.json', data], ['NOTICE.txt', notice]]) {
  const file = new URL(name, import.meta.url);
  if (mode === '--write') writeFileSync(file, text);
  else assert.equal(readFileSync(file, 'utf8'), text, 'stale Test262 fixture ' + name);
}
console.log(`${mode ? 'Extracted' : 'Verified'} 23 checks (32 expressions) from ${division[0].repository}@${division[0].revision}`);
