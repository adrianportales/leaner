// W05 ProjectSnapshot 1.0, see docs/snapshot.md. This reader never resolves
// paths or loads source. Keep unknown wire data away from the compiler host.
import { isUtf8 } from 'node:buffer';
import { createHash } from 'node:crypto';

const hash = bytes => createHash('sha256').update(bytes).digest('hex');
const hex = value => typeof value === 'string' && /^[0-9a-f]*$/.test(value);
const kinds = new Set(['module', 'config', 'lock', 'package', 'declaration']);

function check(condition, reason) {
  if (!condition) throw new Error('Invalid ProjectSnapshot: ' + reason);
}

// Bound nesting and collection sizes before JSON.parse allocates containers.
// The largest record in this schema has thirteen keys. Every wire string
// uses printable ASCII without spaces or escapes, including hex JS text.
function parse(bytes) {
  check(bytes instanceof Uint8Array && bytes.byteLength <= 1048576, 'frame');
  const text = Buffer.from(bytes).toString('latin1');
  const remaining = [];
  let quoted = false;
  for (const c of text) {
    check(c >= '!' && c <= '~' && c !== '\\', 'wire character');
    if (c === '"') quoted = !quoted;
    if (quoted) continue;
    if (c === '{' || c === '[') {
      check(remaining.length < 8, 'depth');
      remaining.push(c === '[' ? 256 : 13);
    } else if (c === ']' || c === '}') {
      remaining.pop();
    } else if (c === ',') {
      const top = remaining.length - 1;
      check(remaining[top] > 1, 'collection size');
      remaining[top]--;
    }
  }
  let value;
  try {
    value = JSON.parse(text);
  } catch {
    throw new Error('Invalid ProjectSnapshot: JSON');
  }
  // In particular, JSON.parse would silently keep the last duplicate key.
  check(JSON.stringify(value) === text, 'noncanonical JSON');
  return value;
}

function record(value, fields) {
  check(value !== null && typeof value === 'object' && !Array.isArray(value), 'record');
  const keys = Object.keys(value);
  check(keys.length === fields.length && keys.every((key, i) => key === fields[i]), 'record keys');
}

function records(rows, fields, order) {
  check(Array.isArray(rows), 'array');
  for (const [i, row] of rows.entries()) {
    record(row, fields);
    if (order) check(typeof row[order] === 'string' && (!i || rows[i - 1][order] < row[order]), 'order');
  }
}

export function namespace(paths) {
  const ids = new Set();
  for (const path of paths) {
    check(path.length > 0 && path.length <= 240, 'path length');
    for (const part of path.split('/')) {
      check(/^[A-Za-z0-9._-]+$/.test(part) && !part.endsWith('.') &&
        !/^(con|prn|aux|nul|com[1-9]|lpt[1-9])(\.|$)/i.test(part), 'path segment');
    }
    const id = path.toLowerCase();
    check(!ids.has(id), 'conflicting paths');
    ids.add(id);
  }
  for (const id of ids) {
    for (let i = id.indexOf('/'); i !== -1; i = id.indexOf('/', i + 1)) {
      check(!ids.has(id.slice(0, i)), 'file used as directory');
    }
  }
}

function textUnits(value) {
  check(hex(value) && value.length % 4 === 0 && value.length <= 16384, 'UTF-16 units');
}

function checkFiles(p) {
  records(p.files, ['bytes', 'digest', 'encoding', 'kind', 'path'], 'path');
  records(p.aliases, ['path', 'target'], 'path');
  records(p.probes, ['path', 'state'], 'path');
  const files = new Map();
  for (const file of p.files) {
    check(kinds.has(file.kind), 'file kind');
    check(hex(file.bytes) && file.bytes.length % 2 === 0 && file.bytes.length <= 131072, 'file bytes');
    const bytes = Buffer.from(file.bytes, 'hex');
    check(file.digest === hash(bytes), 'file digest');
    check(isUtf8(bytes) && file.encoding === (file.bytes.startsWith('efbbbf') ? 'utf8-bom' : 'utf8'), 'encoding');
    files.set(file.path, file.kind);
  }
  const aliases = new Map(p.aliases.map(a => [a.path, a.target]));
  const paths = [...files.keys(), ...aliases.keys()];
  for (const { path, state } of p.probes) {
    check(state === (files.has(path) ? 'present' : 'missing'), 'probe');
    if (state === 'missing') paths.push(path);
  }
  namespace(paths);

  const resolved = new Set(files.keys());
  for (const path of aliases.keys()) {
    const chain = new Set();
    let target = path;
    while (!resolved.has(target)) {
      check(aliases.has(target) && !chain.has(target), 'alias chain');
      chain.add(target);
      target = aliases.get(target);
    }
    for (const id of chain) resolved.add(id);
  }
  records(p.runtime, ['path', 'value'], 'path');
  for (const { path, value } of p.runtime) {
    check(resolved.has(path), 'runtime path');
    textUnits(value);
  }
  return files;
}

function checkProject(p) {
  record(p, ['aliases', 'case', 'configs', 'edges', 'entry', 'environment', 'files',
    'probes', 'profile', 'roots', 'runtime', 'symlinks', 'tools']);
  check(p.profile === 'ts5.9.3-strict-es2022-esnext-bundler' &&
    p.case === 'sensitive' && p.symlinks === 'reject', 'profile');
  const files = checkFiles(p);
  const modulePath = path => files.get(path) === 'module';
  check(Array.isArray(p.roots) && p.roots.includes(p.entry) && p.roots.every(modulePath) &&
    new Set(p.roots).size === p.roots.length, 'roots');
  check(Array.isArray(p.configs) && p.configs.every(id => files.get(id) === 'config') &&
    new Set(p.configs).size === p.configs.length &&
    p.configs.length === p.files.filter(f => f.kind === 'config').length, 'configs');
  records(p.edges, ['from', 'specifier', 'to']);
  for (const { from, specifier, to } of p.edges) {
    textUnits(specifier);
    check(modulePath(from) && modulePath(to) && specifier.length > 0, 'edge');
  }
  records(p.environment, ['name', 'value'], 'name');
  for (const { name, value } of p.environment) {
    check(/^[A-Z_][A-Z0-9_]{0,127}$/.test(name), 'environment name');
    textUnits(value);
  }
}

function freeze(value) {
  if (typeof value === 'object') {
    Object.freeze(value);
    for (const child of Object.values(value)) freeze(child);
  }
  return value;
}

/**
 * @typedef {Readonly<{
 *   bytes: string, digest: string, encoding: 'utf8' | 'utf8-bom',
 *   kind: 'module' | 'config' | 'lock' | 'package' | 'declaration', path: string
 * }>} FileRecord
 * @typedef {Readonly<{
 *   aliases: readonly Readonly<{path: string, target: string}>[],
 *   case: 'sensitive', configs: readonly string[],
 *   edges: readonly Readonly<{from: string, specifier: string, to: string}>[],
 *   entry: string, environment: readonly Readonly<{name: string, value: string}>[],
 *   files: readonly FileRecord[],
 *   probes: readonly Readonly<{path: string, state: 'present' | 'missing'}>[],
 *   profile: 'ts5.9.3-strict-es2022-esnext-bundler', roots: readonly string[],
 *   runtime: readonly Readonly<{path: string, value: string}>[], symlinks: 'reject',
 *   tools: Readonly<{adapter: string, compiler: string, host: string,
 *     libraries: readonly Readonly<{digest: string, path: string}>[]}>
 * }>} ProjectSnapshot
 */

/**
 * Decode one canonical document. The frozen result preserves raw hex and
 * UTF-16 units. Digest agreement alone does not authenticate a producer.
 * @param {Uint8Array} bytes
 * @returns {Readonly<{dependencies: readonly string[], digest: string, family: 'ProjectSnapshot',
 *   length: string, major: '1', minor: '0', payload: ProjectSnapshot, producer: string, request: string}>}
 */
export function decodeSnapshot(bytes) {
  const doc = parse(bytes);
  record(doc, ['dependencies', 'digest', 'family', 'length', 'major', 'minor', 'payload', 'producer', 'request']);
  check(doc.family === 'ProjectSnapshot' && doc.major === '1' && doc.minor === '0', 'version');
  const raw = JSON.stringify(doc.payload);
  check(doc.length === String(raw.length) && doc.digest === hash(raw), 'payload length or digest');
  check(hex(doc.producer) && doc.producer.length === 64 &&
    doc.request === hash('ProjectSnapshot/1.0\n' + doc.producer + '\n' + doc.digest), 'request identity');
  checkProject(doc.payload);

  const tools = doc.payload.tools;
  record(tools, ['adapter', 'compiler', 'host', 'libraries']);
  records(tools.libraries, ['digest', 'path'], 'path');
  check(tools.libraries.length > 0, 'libraries');
  namespace(tools.libraries.map(lib => lib.path));
  const expected = [tools.adapter, tools.compiler, tools.host, ...tools.libraries.map(lib => lib.digest)];
  check(Array.isArray(doc.dependencies) && doc.dependencies.length === expected.length &&
    expected.every((d, i) => hex(d) && d.length === 64 && doc.dependencies[i] === d), 'dependencies');
  return freeze(doc);
}
