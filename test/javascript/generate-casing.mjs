// Regenerate with node test/javascript/generate-casing.mjs /path/to/ucd [--check]
// Obtain UnicodeData.txt, SpecialCasing.txt and DerivedCoreProperties.txt
// from https://www.unicode.org/Public/16.0.0/ucd/. Builds use the committed
// data and never invoke this script. No network access is needed here.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const [directory, mode] = process.argv.slice(2);
assert(directory && (!mode || mode === '--check'), 'expected a Unicode 16.0.0 directory [--check]');
const digests = {
  UnicodeData: 'ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f',
  SpecialCasing: '8d5de354eef79f2395a54c9c7dcebbaf3d30fc962d0f85611ea97aa973a0c451',
  DerivedCoreProperties: '39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd',
};

function rows(name) {
  const bytes = readFileSync(join(directory, name + '.txt'));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), digests[name], name);
  return bytes.toString('utf8').split('\n').map(line => line.split('#')[0].trim())
    .filter(Boolean).map(line => line.split(';').map(field => field.trim()));
}

const hex = text => Number.parseInt(text, 16);
const upper = new Map(), lower = new Map(), context = new Map();
function mapping(table, code, text) {
  const source = hex(code);
  if (!text) return;
  const target = text.split(' ').map(hex);
  if (target.length === 1 && target[0] === source) table.delete(source);
  else table.set(source, target);
}

for (const row of rows('UnicodeData')) {
  mapping(upper, row[0], row[12]);
  mapping(lower, row[0], row[13]);
}
for (const [code, lc, , uc, condition] of rows('SpecialCasing')) {
  if (!condition) {
    mapping(upper, code, uc);
    mapping(lower, code, lc);
  } else if (!/^(lt|tr|az)( |$)/.test(condition)) {
    // The only non-locale condition in Unicode 16.0.0 is handled in Lean.
    assert.deepEqual([code, lc, uc, condition], ['03A3', '03C2', '03A3', 'Final_Sigma']);
  }
}
for (const [range, property] of rows('DerivedCoreProperties')) {
  if (property !== 'Cased' && property !== 'Case_Ignorable') continue;
  const [start, end = start] = range.split('..').map(hex);
  for (let c = start; c <= end; c++) {
    // Ignore takes precedence for characters with *both* properties.
    if (property === 'Case_Ignorable' || !context.has(c))
      context.set(c, property === 'Case_Ignorable' ? 1 : 2);
  }
}

// Combine neighboring mappings with the same delta. Alternating ranges
// (stride 2) leave the other parity unmapped. Never group expansions.
function ranges(table) {
  const result = [];
  for (const [c, value] of [...table].sort(([a], [b]) => a - b)) {
    const prev = result.at(-1);
    const gap = prev ? c - prev.end : 0;
    const fits = prev && (table === context
      ? gap === 1 && prev.value === value
      : gap <= 2 && (!prev.stride || gap === prev.stride) && value.length === 1 &&
        prev.value.length === 1 && value[0] - c === prev.value[0] - prev.start);
    if (fits) {
      prev.end = c;
      prev.stride = gap;
    } else {
      result.push({ start: c, end: c, stride: 0, value });
    }
  }
  return result;
}

function digits(n, width) {
  assert(Number.isSafeInteger(n) && n >= 0 && n < 16 ** width);
  return n.toString(16).padStart(width, '0');
}

function encode({ start, end, stride, value }) {
  const key = digits(end - start, 3) + digits(start, 5);
  if (typeof value === 'number') return digits(value, 1) + key;
  assert(value.length <= 3 && value.every(c => c > 0));
  const [a, b = 0, c = 0] = value;
  return digits(c, 5) + digits(b, 5) + digits(a, 5) + digits(stride || 1, 1) + key;
}

function generate(name, table) {
  const spans = ranges(table);
  const bits = table === context ? 36 : 96;
  const blockSize = Math.floor(384 / bits);
  const blocks = [];
  for (let i = 0; i < spans.length; i += blockSize) {
    const entries = spans.slice(i, i + blockSize).map(encode).reverse();
    blocks.push('    0x' + entries.join('_'));
  }
  // Each 2048-point page indexes the slice of intersecting ranges.
  // Page 64 covers everything past the first two Unicode planes.
  const pages = [];
  assert(spans.length < 1024);
  for (let i = 0; i <= 64; i++) {
    const lo = spans.findIndex(s => s.end >= i * 2048);
    const hi = i === 64 ? spans.length : spans.findLastIndex(s => s.start < (i + 1) * 2048) + 1;
    pages.push(digits(lo < 0 || lo >= hi ? 0 : (hi << 10) + lo, 5));
  }
  const index = [];
  for (let i = 0; i < pages.length; i += 16)
    index.push('    0x' + pages.slice(i, i + 16).reverse().join('_'));
  return 'private def ' + name + ' : Ranges :=\n  ⟨' + bits + ', #[\n' +
    index.join(',\n') + '\n  ], #[\n' + blocks.join(',\n') + '\n  ]⟩';
}

const file = new URL('../../Leaner/Source/Casing.lean', import.meta.url);
const original = readFileSync(file, 'utf8');
const begin = '-- BEGIN generated Unicode 16.0.0 tables\n';
const end = '\n-- END generated tables';
const i = original.indexOf(begin), j = original.indexOf(end);
assert(0 <= i && i < j);
const tables = [generate('upper', upper), generate('lower', lower), generate('context', context)];
const updated = original.slice(0, i + begin.length) + tables.join('\n\n') + original.slice(j);
if (mode === '--check') assert.equal(updated, original);
else writeFileSync(file, updated);
