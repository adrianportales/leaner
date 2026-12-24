// Compare the standalone CLI and Node on the same small scripts.
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const exe = process.platform === 'win32' ? 'lemma.exe' : 'lemma';
const bin = fileURLToPath(new URL('../../.lake/build/bin/' + exe, import.meta.url));
const options = { env: {}, windowsHide: true, timeout: 15_000, encoding: 'utf8' };

function fixture(t) {
  const dir = mkdtempSync(join(tmpdir(), 'lemma-assignment-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  return join(dir, 'script.js');
}

test('100 assignment and pattern calls agree with Node', t => {
  const file = fixture(t);
  const digest = createHash('sha256');
  const bodies = [
    'let a=x;a+=a*=2;return a;',
    'let a=x;a**=2;a%=5;return a;',
    'let a=x;a<<=2;a|=1;a^=6;a>>>=1;return a;',
    'let a=x;a||=bump(1);a&&=x+1;return a;',
    'let a=null;a??=x;a??=bump(2);return a;',
    'let [a,,b=a+1,...r]=[x];return a+b+r.length;',
    'let {a:y,b=3,...r}={a:x,z:2};return y+b+r.z;',
    'const {a:[b,c=b]}={a:[x]};return b+c;',
    'let a=x,b=x+1;[a,b]=[b,a];return a*3+b;',
    'let y;({n:y=bump(2)}={n:x});return y;'
  ];
  // Each batch fits within the script byte limit. The total exposes any
  // accidental evaluation of a skipped assignment or default.
  for (let start = 0; start < bodies.length; start += 5) {
    let code = 'let total=0;function bump(n){total=total+n;return total;}\n';
    for (let i = start; i < start + 5; i++) {
      code += `function f${i}(x){${bodies[i]}}\n`;
      for (let x = 0; x < 10; x++) code += `console.log(f${i}(${x}));\n`;
    }
    writeFileSync(file, code + 'console.log(total);');
    const expected = execFileSync(process.execPath, [file], options);
    assert.equal(execFileSync(bin, ['run', file], options), expected);
    digest.update(expected);
  }
  t.diagnostic('Output SHA-256 ' + digest.digest('hex'));
});

test('string indices and object rest read own properties', t => {
  const file = fixture(t);
  writeFileSync(file, 'const {0:a,3:b=7,...r}="hi";console.log(a);console.log(b);console.log(r[1]);');
  assert.equal(execFileSync(bin, ['run', file], options), 'h\n7\ni\n');
});

test('unsupported array methods and literal property writes report no output', t => {
  const file = fixture(t);
  for (const source of ['let [...x]=[1];x.join();', 'let o={x:1};o.x+=1;']) {
    writeFileSync(file, 'console.log(1);' + source);
    const result = spawnSync(bin, ['run', file], options);
    assert.ifError(result.error);
    assert.equal(result.status, 2);
    assert.equal(result.stdout, '');
    assert.match(result.stderr, /unsupported/);
  }
});

test('a missing callee fails before its argument is evaluated', t => {
  const file = fixture(t);
  writeFileSync(file, 'let [...x]=[1];assert(Array.isArray(x));');
  const result = spawnSync(bin, ['run', file], options);
  assert.ifError(result.error);
  assert.equal(result.status, 1);
  assert.equal(result.stdout, '');
  assert.match(result.stderr, /referenceError/);
});
