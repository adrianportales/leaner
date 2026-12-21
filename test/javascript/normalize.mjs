// Optional exhaustive check with Node 22.16.0. Run in Bash from the repository root.
// mkdir -p target
// lake build Leaner.Source.Normalize
// lake env lean -c target/normalize.c test/javascript/normalize.lean
// ir=.lake/build/ir/Leaner
// leanc -O1 -o target/normalize "$ir"/Runtime/{Binary64,Arithmetic,Bitwise,Number}.c "$ir"/Source/{Value,Normalize}.c target/normalize.c
// node test/javascript/normalize.mjs --inputs [NormalizationTest.txt] >target/normalize.in
// target/normalize <target/normalize.in >target/normalize.bin
// node test/javascript/normalize.mjs target/normalize.bin [NormalizationTest.txt]
//
// Supply the same optional file from https://www.unicode.org/Public/16.0.0/ucd/
// to both invocations to add the Unicode conformance suite. All checks run offline.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const [mode, suite] = process.argv.slice(2);
const forms = ['NFC', 'NFD', 'NFKC', 'NFKD'];
const part1 = new Set(), cases = [];

if (suite) {
  const bytes = readFileSync(suite);
  assert.equal(createHash('sha256').update(bytes).digest('hex'),
    'd811971453e7075e1ad56fb1b301eece5aa80757b81f6156e74a1bfb3ae5ceb1');
  let part;
  for (const line of bytes.toString('utf8').split('\n')) {
    const data = line.split('#')[0].trim();
    if (!data) continue;
    if (data.startsWith('@')) {
      part = data;
      continue;
    }
    const columns = data.split(';').slice(0, 5).map(column =>
      String.fromCodePoint(...column.trim().split(/\s+/).map(token => Number.parseInt(token, 16))));
    if (part === '@Part1') part1.add(columns[0].codePointAt(0));
    // Each row specifies all four forms of each of the five columns.
    const [, c, d, kc, kd] = columns;
    for (const [i, input] of columns.entries()) {
      cases.push([input, i < 3 ? [c, d, kc, kd] : [kc, kd, kc, kd]]);
    }
  }
}

const official = cases.length;
cases.push([''], ['A' + '\u030a\u0323\u0334'.repeat(2048)]);
for (let cp = 0xd800; cp < 0xe000; cp++) {
  const unit = String.fromCharCode(cp);
  cases.push(['A' + unit + '\u030a\ud835\udc00' + unit + 'e\u0301\ud800']);
}

if (mode === '--inputs') {
  for (const [s] of cases) {
    process.stdout.write(Array.from({ length: s.length }, (_, i) => s.charCodeAt(i)).join(' ') + '\n');
  }
} else {
  assert.equal(process.versions.unicode, '16.0', 'use a Node binary with Unicode 16.0');
  const actual = readFileSync(mode);
  let offset = 0, checked = 0;
  function check(input, expected) {
    for (const [i, form] of forms.entries()) {
      const n = actual.readUInt16LE(offset);
      offset += 2;
      const output = actual.toString('utf16le', offset, offset + 2 * n);
      offset += 2 * n;
      const node = input.normalize(form);
      if (output !== node || (expected && output !== expected[i])) {
        assert.fail(JSON.stringify({ input, form, output, node, unicode: expected?.[i] }));
      }
      checked++;
    }
  }
  for (let cp = 0; cp <= 0x10ffff; cp++) {
    const x = String.fromCodePoint(cp);
    // Singletons omitted from Part 1 must be stable in every form.
    check(x, suite && !part1.has(cp) ? [x, x, x, x] : undefined);
  }
  for (const [input, expected] of cases) check(input, expected);
  assert.equal(offset, actual.length, 'unexpected result length');
  console.log(`${checked} results matched Node ${process.version}, including ${official * 4} Unicode row checks`);
}
