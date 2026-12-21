// node test/javascript/generate-normalize.mjs /path/to/ucd [--check]
// Supply UnicodeData.txt and DerivedNormalizationProps.txt from
// https://www.unicode.org/Public/16.0.0/ucd/. The generated Lean module
// contains the Unicode license. Builds and tests never run the generator.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const [directory, mode] = process.argv.slice(2);
assert(directory && (!mode || mode === '--check'), 'expected a Unicode 16.0.0 directory [--check]');

function rows(name, digest) {
  const bytes = readFileSync(join(directory, name + '.txt'));
  assert.equal(createHash('sha256').update(bytes).digest('hex'), digest, name);
  return bytes.toString('utf8').split('\n').map(line => line.split('#')[0].trim())
    .filter(Boolean).map(line => line.split(';').map(field => field.trim()));
}

const hex = text => Number.parseInt(text, 16);
const excluded = new Set();
for (const [range, prop] of rows('DerivedNormalizationProps',
  '4d4c03892dea9146d674b686e495df2d55a28d071ac474041d73518f887abddc')) {
  if (prop !== 'Full_Composition_Exclusion') continue;
  const [lo, hi = lo] = range.split('..').map(hex);
  for (let c = lo; c <= hi; c++) excluded.add(c);
}

const classes = new Map(), mappings = new Map();
const buckets = Array.from({ length: 1021 }, () => []);
for (const [code, , , ccc, , mapping] of rows('UnicodeData',
  'ff58e5823bd095166564a006e47d111130813dcf8bf234ef79fa51a870edb48f')) {
  const cp = hex(code);
  // Guard the fast-path bounds used in the Lean implementation.
  if (ccc !== '0') {
    assert(cp >= 0x300);
    classes.set(cp, Number(ccc));
  }
  if (!mapping) continue;
  assert(cp >= 0xa0 && cp < 0x30000 && (cp < 0xac00 || cp >= 0xd7a4));
  const compat = mapping.startsWith('<');
  const parts = mapping.split(' ').slice(compat ? 1 : 0).map(hex);
  mappings.set(cp, { compat, parts });
  if (!compat && !excluded.has(cp)) {
    // Only primary canonical pairs participate in recomposition.
    assert.equal(parts.length, 2);
    assert(parts[1] >= 0x300);
    assert([...parts, cp].every(c => c < 0x20000));
    const key = parts[0] * 0x20000 + parts[1];
    buckets[key % buckets.length].push(key * 0x20000 + cp);
  }
}

// Flatten recursively before packing. Lookup of one input character then
// requires a single mapping entry, even for multi-level decompositions.
function expand(cp, compatibility) {
  const entry = mappings.get(cp);
  if (!entry || (entry.compat && !compatibility)) {
    // All Hangul syllables in this version are handled directly by Lean.
    assert(cp < 0xac00 || cp >= 0xd7a4);
    return [cp];
  }
  return entry.parts.flatMap(c => expand(c, compatibility));
}

const pool = [], offsets = new Map();
function intern(seq) {
  const key = seq.join(',');
  if (!offsets.has(key)) {
    assert(seq.length > 0 && seq.length < 64 && seq.every(c => c < 0x40000));
    offsets.set(key, pool.length);
    pool.push(seq[0] + (seq.length - 1) * 0x40000, ...seq.slice(1));
  }
  return offsets.get(key);
}

const records = new Map(), duals = [];
for (const cp of mappings.keys()) {
  const d = expand(cp, false), kd = expand(cp, true);
  if (d.length === 1 && d[0] === cp) {
    records.set(cp, intern(kd) * 4 + 2);
  } else if (d.join(',') === kd.join(',')) {
    records.set(cp, intern(d) * 4 + 1);
  } else {
    records.set(cp, duals.length * 4 + 3);
    duals.push(intern(d) + 65536 * intern(kd));
  }
}
assert(pool.length < 0x4000);

const spans = [], pairs = [];
for (const bucket of buckets) {
  assert(bucket.length < 16 && pairs.length < 4096);
  spans.push(pairs.length + 4096 * bucket.length);
  pairs.push(...bucket);
}

// Emit fixed-width unsigned cells in short blocks. Within a block the
// least-significant digits have the lowest index.
function packed(width, cells) {
  const rows = [], groups = [], perRow = Math.floor(1024 / width);
  assert(width % 4 === 0);
  for (let i = 0; i < cells.length; i += perRow) {
    const row = cells.slice(i, i + perRow).reverse().map(n => {
      assert(Number.isSafeInteger(n) && 0 <= n && n < 2 ** width);
      return n.toString(16).padStart(width / 4, '0');
    });
    rows.push('      0x' + row.join(''));
  }
  for (let i = 0; i < rows.length; i += 16)
    groups.push('    #[\n' + rows.slice(i, i + 16).join(',\n') + '\n    ]');
  return '⟨' + width + ', #[\n' + groups.join(',\n') + '\n  ]⟩';
}

// Two levels of sparse page indices avoid materializing identity mappings.
function sparse(width, table) {
  const pages = [], tiles = [], cells = [];
  const last = Math.max(...table.keys());
  for (let start = 0; start <= last; start += 256) {
    const page = [];
    for (let i = start; i < start + 256; i += 16) {
      const tile = Array.from({ length: 16 }, (_, j) => table.get(i + j) ?? 0);
      const present = tile.some(Boolean);
      page.push(present ? cells.length / 16 + 1 : 0);
      if (present) cells.push(...tile);
    }
    const present = page.some(Boolean);
    pages.push(present ? tiles.length / 16 + 1 : 0);
    if (present) tiles.push(...page);
  }
  return '⟨' + [packed(8, pages), packed(12, tiles), packed(width, cells)].join(',\n   ') + '⟩';
}

const tables = [
  'private def decomposition : Sparse :=\n  ' + sparse(16, records),
  'private def combining : Sparse :=\n  ' + sparse(8, classes),
  'private def bothForms : Packed :=\n  ' + packed(32, duals),
  'private def sequences : Packed :=\n  ' + packed(24, pool),
  'private def buckets : Packed :=\n  ' + packed(16, spans),
  'private def compositions : Packed :=\n  ' + packed(52, pairs),
];

const file = new URL('../../Leaner/Source/Normalize.lean', import.meta.url);
const original = readFileSync(file, 'utf8');
const begin = '-- BEGIN generated Unicode 16.0.0 tables\n', end = '\n-- END generated tables';
const i = original.indexOf(begin), j = original.indexOf(end);
assert(0 <= i && i < j);
const updated = original.slice(0, i + begin.length) + tables.join('\n\n') + original.slice(j);
if (mode === '--check') assert.equal(updated, original);
else writeFileSync(file, updated);
