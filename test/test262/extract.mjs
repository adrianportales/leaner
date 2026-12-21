// Read only pinned W03 inputs as data. Preserve signs, grouping and row IDs.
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
// This is a harness data table. Read its three pinned columns without
// executing the file or deriving any expected result from a conversion.
const table = cases.find(c => c.original.path === 'harness/byteConversionValues.js');
const lines = get(table.original).split('\n');
const { rows: count, firstLine } = table.expected;
function column(name) {
  const start = firstLine[name] - 1;
  assert.equal(lines[start - 1].trim(), name + ': [');
  assert.equal(lines[start + count].trim(), '],');
  return lines.slice(start, start + count).map((line, index) => {
    const literal = line.split('//')[0].trim().replace(/,$/, '');
    if (name === 'values') {
      assert.match(literal, /^(?:undefined|NaN|-?Infinity|-?\d+(?:\.\d+)?(?:e-\d+)?)$/);
      return literal;
    }
    assert.match(literal, /^-?\d+$/);
    const value = Number(literal);
    const min = name === 'Int32' ? -(2 ** 31) : 0;
    assert.ok(value >= min && value < min + 2 ** 32, name + ' row ' + index);
    return value;
  });
}
const signed = column('Int32');
const unsigned = column('Uint32');
const conversions = column('values').map((token, index) => {
  assert.equal(token === 'undefined', index === table.deferred.index);
  return [index, token, signed[index], unsigned[index]];
});
assert.equal((conversions.length - 1) * 2, 110);
const notice = '// Copyright 2009 the Sputnik authors.  All rights reserved.\n' + lines[0] + '\n' +
  '// Copyright (C) 2017 Robin Templeton. All rights reserved.\n' +
  '// Copyright (C) 2017 Josh Wolfe. All rights reserved.\n\n' +
  get(division[0].license).replace(/[ \t]+$/gm, '').trimEnd() + '\n';
const json = values => '[\n' + values.map(r => '  ' + JSON.stringify(r)).join(',\n') + '\n]\n';
for (const [name, text] of [
  ['division.json', json(rows)], ['conversions.json', json(conversions)], ['NOTICE.txt', notice],
]) {
  const file = new URL(name, import.meta.url);
  if (mode === '--write') writeFileSync(file, text);
  else assert.equal(readFileSync(file, 'utf8'), text, 'stale Test262 fixture ' + name);
}
console.log(`${mode ? 'Extracted' : 'Verified'} 23 division checks (32 expressions) and 110 numeric conversions from ${division[0].repository}@${division[0].revision}`);
