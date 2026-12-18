// Independent reference construction for review. Never refresh expected
// bytes as a side effect of running tests. Print one named fixture on request.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, readdirSync, writeFileSync } from 'node:fs';

const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const producer = '1'.repeat(64);
const profile = 'ts5.9.3-strict-es2022-esnext-bundler';
const tools = {
  adapter: 'a'.repeat(64), compiler: 'b'.repeat(64), host: 'c'.repeat(64),
  libraries: [{ digest: 'd'.repeat(64), path: 'lib.es5.d.ts' }],
};
const path = 'src/main.ts';
function file(path, kind, raw) {
  const bytes = Buffer.from(raw).toString('hex');
  return { bytes, digest: hash(raw), encoding: bytes.startsWith('efbbbf') ? 'utf8-bom' : 'utf8', kind, path };
}
function project(prefix = '', newline = '\n') {
  return {
    aliases: [{ path: 'alias.ts', target: 'other.ts' }, { path: 'other.ts', target: path }],
    case: 'sensitive', configs: [], edges: [], entry: path, environment: [],
    files: [
      file('package-lock.json', 'lock', '{}\n'),
      file(path, 'module', prefix + 'export const mark = "🚀";' + newline),
    ],
    probes: [{ path, state: 'present' }, { path: 'src/missing.ts', state: 'missing' }],
    profile, roots: [path], runtime: [], symlinks: 'reject', tools,
  };
}
function wrap(payload) {
  const bytes = JSON.stringify(payload);
  const digest = hash(bytes);
  return JSON.stringify({
    dependencies: [tools.adapter, tools.compiler, tools.host, tools.libraries[0].digest],
    digest, family: 'ProjectSnapshot', length: String(Buffer.byteLength(bytes)),
    major: '1', minor: '0', payload, producer, request: hash('ProjectSnapshot/1.0\n' + producer + '\n' + digest),
  });
}
const base = wrap(project());
const vectors = new Map();
function add(name, wire) {
  assert.ok(!vectors.has(name + '.wire') && (name === 'ok-lf' || wire !== base));
  vectors.set(name + '.wire', wire);
}
add('ok-lf', base);
add('ok-bom', wrap(project('\ufeff')));
add('ok-crlf', wrap(project('', '\r\n')));
const graph = project();
graph.configs = ['tsconfig.json'];
graph.files.push(file('tsconfig.json', 'config', '{}'));
graph.edges.push({ from: path, specifier: '002e002f006d00610069006e002e006a0073', to: path });
graph.environment.push({ name: 'EMPTY', value: '' });
graph.runtime.push({ path: 'alias.ts', value: 'd8000000d83dde80' });
add('ok-graph', wrap(graph));

// The inner corruptions have valid framing and freshly computed outer hashes.
for (const [name, mutate] of Object.entries({
  'alias-cycle': p => p.aliases[1].target = 'alias.ts',
  'dangling-alias': p => p.aliases[0].target = 'missing.ts',
  'duplicate-id': p => p.files.push(p.files[1]),
  'duplicate-root': p => p.roots.push(path),
  'case-collision': p => p.aliases.push({ path: 'src/MAIN.ts', target: path }),
  'path-escape': p => p.files[0].path = '../lock',
  'encoding': p => p.files[1].encoding = 'utf8-bom',
  'file-hash': p => p.files[0].digest = producer,
  'invalid-utf8': p => p.files[1] = file(path, 'module', Buffer.from([0xed, 0xa0, 0x80])),
  'missing-hit': p => p.probes[0].state = 'missing',
  'unordered': p => p.files.reverse(),
  'unit': p => p.runtime.push({ path, value: '00a' }),
  'missing-config': p => p.configs.push('tsconfig.json'),
  'invalid-kind': p => p.files[0].kind = 'unknown',
  'field': p => p.unknown = [],
})) {
  const p = structuredClone(project());
  mutate(p);
  add('bad-' + name, wrap(p));
}
add('bad-duplicate-key', base.replace('"major":"1"', '"major":"2","major":"1"'));
add('bad-version', base.replace('"minor":"0"', '"minor":"1"'));
add('bad-short', base.replace(/"length":"\d+"/, '"length":"1"'));
add('bad-overflow', base.replace(/"length":"\d+"/, '"length":"18446744073709551616"'));
add('bad-decimal', base.replace('"length":"', '"length":"0'));
add('bad-dependency', base.replace(tools.adapter, producer));
add('bad-digest', base.replace(JSON.parse(base).digest, producer));
add('bad-request', base.replace(JSON.parse(base).request, producer));
add('bad-trailing', base + '[]');
add('bad-truncated', base.slice(0, -1));
add('bad-whitespace', base.replace('{"dependencies"', '{ "dependencies"'));
add('bad-escape', base.replace('ProjectSnapshot', '\\u0050rojectSnapshot'));

if (process.argv[2] === '--write-new') {
  for (const [name, bytes] of vectors) writeFileSync(new URL(name, import.meta.url), bytes, { flag: 'wx' });
} else if (process.argv.length === 3) {
  const bytes = vectors.get(process.argv[2]);
  assert.ok(bytes);
  process.stdout.write(bytes);
} else {
  const files = readdirSync(new URL('.', import.meta.url)).filter(f => f.endsWith('.wire')).sort();
  assert.deepEqual(files, [...vectors.keys()].sort());
  for (const f of files) assert.deepEqual(readFileSync(new URL(f, import.meta.url)), Buffer.from(vectors.get(f)), f);
  console.log(files.length, 'vectors checked', hash(files.map(f => f + '\n' + hash(vectors.get(f)) + '\n').join('')));
}
