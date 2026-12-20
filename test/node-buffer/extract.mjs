// Offline derivation from four reviewed Node.js blobs. Only process these
// exact files as text. Never import a cached test or run its setup.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { lstatSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import sources from '../corpus/sources.json' with { type: 'json' };

const { repository, revision, files } = sources.Node;
const pins = {
  'test/parallel/test-buffer-readint.js': '7fbff2708f18c20c2c2d36079c1de183a4922d67093de93eb7364b42c272fcc7',
  'test/parallel/test-buffer-readuint.js': 'a9685e68642a72179368a4fd5cb68710f7dbd07ac79fab840b44732b384cfcce',
  'lib/internal/buffer.js': '5640599bf73b82806b4936cfe00ce28b12f082c23b9396393c80cbb12574fa69',
  LICENSE: files.LICENSE,
};
const [cache, mode] = process.argv.slice(2);
assert.ok(cache && (!mode || mode === '--write'), 'usage: node test/node-buffer/extract.mjs CACHE [--write]');

function source(path) {
  let file = resolve(cache);
  for (const part of [...repository.split('/'), revision, ...path.split('/')]) {
    assert.ok(lstatSync(file).isDirectory(), file);
    file = join(file, part);
  }
  const stat = lstatSync(file);
  assert.ok(stat.isFile() && stat.nlink === 1 && stat.size < 1024 ** 2, file);
  const bytes = readFileSync(file);
  assert.equal(createHash('sha256').update(bytes).digest('hex'), pins[path], path);
  return bytes.toString('utf8');
}

// The selected assertions are straight-line reads following Buffer.from
// and literal byte stores. Record the entire backing store before each read.
function assertions(kind, count) {
  const text = source('test/parallel/test-buffer-read' + kind.toLowerCase() + '.js');
  const rows = [];
  let buffer, variable;
  for (const [index, line] of text.split('\n').entries()) {
    const init = line.match(/^  const (buffer|data) = Buffer\.from\((\[.*\])\);$/);
    if (init) {
      variable = init[1];
      buffer = Buffer.from(init[2].slice(1, -1).split(', ').map(Number));
    }
    const store = line.match(/^  (buffer|data)\[(\d+)\] = (0x[\da-f]+);$/);
    if (store) {
      assert.equal(store[1], variable);
      assert.ok(+store[2] < buffer.length);
      buffer[+store[2]] = Number(store[3]);
    }
    if (!line.includes('assert.strictEqual')) continue;
    const read = line.match(/^  assert\.strictEqual\((buffer|data)\.(readU?Int(8|16|32)?(?:BE|LE)?)\((\d+)(?:, (\d+))?\), (-?\d+|0x[\da-f]+)\);$/);
    assert.ok(read, line);
    const [, name, method, bits, offset, length, expected] = read;
    assert.equal(name, variable);
    assert.ok(method.startsWith('read' + kind));
    const width = bits ? Number(bits) / 8 : Number(length);
    assert.ok(width >= 1 && width <= 6 && +offset + width <= buffer.length);
    rows.push([index + 1, method, buffer.toString('hex'), +offset, width, Number(expected)]);
  }
  assert.equal(rows.length, count);
  return rows.map(row => '    ' + JSON.stringify(row)).join(',\n');
}

// Specialize the in-bounds arithmetic after Node's validation and bounds
// checks. Each byte is a scalar parameter. The pinned functions consume
// ++offset in source order. The one explicit offset + 4 is independent.
function readers() {
  const impl = source('lib/internal/buffer.js');
  const functions = [];
  for (const match of impl.matchAll(/^function (readU?Int(8|16|24|32|40|48)(?:BE|LE)?)\([^]*?^\}/gm)) {
    const [fn, name, bits] = match;
    const width = +bits / 8;
    const args = Array.from({ length: width }, (_, i) =>
      width === 1 ? 'val' : i === 0 ? 'first' : i === width - 1 ? 'last' : 'b' + i);
    let cursor = 0;
    const parts = fn.split(/\n    boundsError\([^\n]+;\n\n/);
    assert.equal(parts.length, 2, name);
    const body = parts[1]
      .replace(/(?:this|buf)\[\+\+offset\]/g, () => args[++cursor])
      .replace('buf[offset + 4]', 'b4')
      .replace(/2 \*\* (7|8|15|16|23|24|32)\b/g, (_, n) => String(2 ** Number(n)));
    assert.doesNotMatch(body, /offset|\*\*|undefined/);
    const params = args.map(a => a + ': number').join(', ');
    functions.push(`export function ${name}(${params}): number {\n${body}`);
  }
  assert.equal(functions.length, 22);
  return functions.join('\n\n');
}

const license = source('LICENSE').split('The externally maintained libraries used by Node.js are:')[0];
const output = {
  'NOTICE.txt': license.trimEnd() + '\n',
  'assertions.json': `{
  "Int": [
${assertions('Int', 42)}
  ],
  "UInt": [
${assertions('UInt', 30)}
  ]
}
`,
  'readers.ts': `// Derived from nodejs/node at ${revision}, lib/internal/buffer.js.
// See NOTICE.txt. Regenerate with extract.mjs.
${readers()}
`,
};
for (const [name, text] of Object.entries(output)) {
  const file = new URL(name, import.meta.url);
  if (mode === '--write') writeFileSync(file, text);
  else assert.equal(readFileSync(file, 'utf8'), text, 'stale fixture ' + name);
}
console.log(`${mode ? 'Extracted' : 'Verified'} 72 numeric assertions and 22 arithmetic functions from ${repository}@${revision}`);
