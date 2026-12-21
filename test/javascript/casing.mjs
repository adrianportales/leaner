// Optional exhaustive comparison from the repository root with Node 22.16.0.
// mkdir -p target
// lake build Leaner.Source.Casing
// lake env lean -c target/casing.c test/javascript/casing.lean
// leanc -O2 -o target/casing .lake/build/ir/Leaner/Source/Casing.c target/casing.c
// target/casing >target/casing.bin
// node test/javascript/casing.mjs target/casing.bin
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

assert.equal(process.versions.unicode, '16.0', 'use a Node binary with Unicode 16.0');
const actual = readFileSync(process.argv[2]);
let offset = 0;
let count = 0;
function check(method, input) {
  const expected = input[method]();
  const n = actual[offset++];
  const output = actual.toString('utf16le', offset, offset + 2 * n);
  if (n !== expected.length || output !== expected) {
    assert.fail(`${method}(${JSON.stringify(input)}): expected ${JSON.stringify(expected)}, got ${JSON.stringify(output)}`);
  }
  offset += 2 * n;
  count++;
}

for (let cp = 0; cp < 0x110000; cp++) {
  const x = String.fromCodePoint(cp);
  check('toUpperCase', x);
  check('toLowerCase', x);
  // A preceding/following cased letter distinguishes ignorable characters
  // from those that interrupt the context, on both sides of capital sigma.
  check('toLowerCase', x + 'Σ');
  check('toLowerCase', 'A' + x + 'Σ');
  check('toLowerCase', 'AΣ' + x);
  check('toLowerCase', 'AΣ' + x + 'A');
  if (0xd800 <= cp && cp < 0xe000) {
    const mixed = '\ud800' + x + '\ud801\udc00' + x + 'Σ\udfff';
    check('toUpperCase', mixed);
    check('toLowerCase', mixed);
  }
}
assert.equal(offset, actual.length, 'unexpected extra bytes');
console.log(`${count} uppercase, lowercase and final-sigma results matched Node ${process.version}`);
