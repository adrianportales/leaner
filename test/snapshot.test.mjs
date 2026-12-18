import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, readdirSync } from 'node:fs';
import test from 'node:test';
import { decodeSnapshot } from '../src/project/decode.mjs';

test('the adapter independently checks every W05 wire vector and preserves accepted bytes', () => {
  const directory = new URL('../tests/w05/', import.meta.url);
  const files = readdirSync(directory).filter(name => name.endsWith('.wire'));
  assert.equal(files.filter(name => name.startsWith('ok-')).length, 4);
  assert.equal(files.filter(name => name.startsWith('bad-')).length, 27);
  for (const file of files) {
    const bytes = readFileSync(new URL(file, directory));
    if (file.startsWith('bad-')) {
      assert.throws(() => decodeSnapshot(bytes), /Invalid ProjectSnapshot/, file);
    } else {
      assert.ok(file.startsWith('ok-'), file);
      const document = decodeSnapshot(bytes);
      assert.deepEqual(Buffer.from(JSON.stringify(document)), bytes, file);
    }
  }
});

// Reseal synthetic mutations to distinguish schema checks from digest checks.
const hash = data => createHash('sha256').update(data).digest('hex');
function source(bytes = Buffer.from('export {};\r\n')) {
  return { bytes: bytes.toString('hex'), digest: hash(bytes), encoding: 'utf8', kind: 'module', path: 'm.ts' };
}
function wire(change = () => {}) {
  const producer = hash('adapter test');
  const payload = {
    aliases: [{ path: 'a.ts', target: 'b.ts' }, { path: 'b.ts', target: 'm.ts' }],
    case: 'sensitive', configs: [], edges: [{ from: 'm.ts', specifier: '006d', to: 'm.ts' }],
    entry: 'm.ts', environment: [{ name: 'X', value: 'd800' }], files: [source()],
    probes: [{ path: 'n.ts', state: 'missing' }], profile: 'ts5.9.3-strict-es2022-esnext-bundler',
    roots: ['m.ts'], runtime: [{ path: 'b.ts', value: '' }], symlinks: 'reject',
    tools: { adapter: producer, compiler: producer, host: producer,
      libraries: [{ digest: producer, path: 'lib.es5.d.ts' }] },
  };
  change(payload);
  const raw = JSON.stringify(payload);
  const digest = hash(raw);
  return Buffer.from(JSON.stringify({
    dependencies: Array(3 + payload.tools.libraries.length).fill(producer),
    digest, family: 'ProjectSnapshot', length: String(Buffer.byteLength(raw)), major: '1', minor: '0',
    payload, producer, request: hash('ProjectSnapshot/1.0\n' + producer + '\n' + digest),
  }));
}

test('module cycles, alias chains, empty text and lone UTF-16 surrogates survive a frozen decode', () => {
  const bytes = wire();
  const { payload } = decodeSnapshot(bytes);
  bytes.fill(0);
  assert.equal(payload.environment[0].value, 'd800');
  assert.equal(payload.runtime[0].value, '');
  assert.equal(payload.edges[0].from, payload.edges[0].to);
  assert.throws(() => { payload.files[0].bytes = ''; }, TypeError);
  assert.throws(() => payload.roots.push('n.ts'), TypeError);
});

test('the decoder bounds framing, sizes and diagnostics', () => {
  const bytes = wire();
  for (const input of [
    Buffer.alloc(1048577), Buffer.from('['.repeat(50000) + ']'.repeat(50000)),
    bytes.subarray(0, -1), Buffer.concat([bytes, Buffer.from('\n')]),
    Buffer.from(bytes.toString().replace('"case"', '"case":"sensitive","case"')),
    Buffer.from(bytes.toString().replace('"minor":"0"', '"minor":0')),
    wire(p => { p.files = [source(Buffer.alloc(65537, 97))]; }),
    wire(p => { p.environment[0].value = '0000'.repeat(4097); }),
    wire(p => { p.edges = Array(257).fill(p.edges[0]); }),
  ]) {
    assert.throws(() => decodeSnapshot(input), e =>
      e instanceof Error && e.message.startsWith('Invalid ProjectSnapshot') && e.message.length < 160);
  }
  decodeSnapshot(wire(p => {
    p.edges = Array(256).fill(p.edges[0]);
    p.environment[0].value = '0000'.repeat(4096);
    p.files = [source(Buffer.alloc(65536, 97))];
  }));
});

test('a consistent payload hash cannot excuse invalid file metadata, references or paths', () => {
  for (const change of [
    p => p.files[0].digest = hash('other'),
    p => p.files[0].encoding = 'utf8-bom',
    p => p.files[0] = source(Buffer.from([0xed, 0xa0, 0x80])),
    p => p.aliases.reverse(), p => p.aliases[1].target = 'a.ts',
    p => p.aliases[1].target = 'b.ts', p => p.aliases[1].path = 'a.ts',
    p => p.aliases[0].target = 'n.ts', p => p.aliases[0].path = 'M.ts',
    p => p.probes[0].path = 'b.ts', p => p.probes[0].state = 'present',
    p => p.roots.push('m.ts'), p => p.configs.push('m.ts'),
    p => p.edges[0].specifier = '', p => p.edges[0].to = 'b.ts',
    p => p.environment[0].value = ['0000'], p => p.runtime[0].path = 'n.ts',
    p => p.environment[0].name = 'A'.repeat(129), p => p.runtime[0].value = 'D800',
    p => p.tools.libraries = [], p => p.files[0].kind = 'declaration',
    p => p.tools.libraries.push({ ...p.tools.libraries[0], path: 'lib.es5.d.ts/sub' }),
    ...['../x', 'a//b', 'A.TS/x', '/x', 'con.js', 'x/Com8', 'x.', 'x'.repeat(241)]
      .map(path => p => { p.probes[0].path = path; }),
  ]) assert.throws(() => decodeSnapshot(wire(change)), /Invalid ProjectSnapshot/, String(change));
});
