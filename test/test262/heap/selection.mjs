// This reviewed allowlist is intentionally separate from the M0 inventory.
// Modes and ordered harness includes apply only to these exact source bytes.
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { sha256 } from '../../baseline/observe.mjs';
import sources from '../../corpus/sources.json' with { type: 'json' };
import { inspect } from '../../corpus/verify-cache.mjs';

const bytes = readFileSync(new URL('selection.json', import.meta.url));
const lock = JSON.parse(bytes);
export const selectionSha256 = sha256(bytes);
export const { repository, revision, license } = sources.Test262;
assert.equal(lock.revision, revision);

export const startup = ['harness/assert.js', 'harness/sta.js'];
const pins = new Map([license, ...startup].map(path => [path, sources.Test262.files[path]]));

function pin(path, hash) {
  assert.match(hash, /^[0-9a-f]{64}$/);
  assert.ok(!pins.has(path), 'duplicate pin ' + path);
  const known = sources.Test262.files[path];
  if (known) assert.equal(hash, known);
  pins.set(path, hash);
}

for (const [path, hash] of Object.entries(lock.includes)) {
  assert.match(path, /^harness\/[a-zA-Z0-9_-]+\.js$/);
  pin(path, hash);
}
export const dependencies = Object.fromEntries(pins);

export const cases = lock.cases.map(([mode, path, hash, ...names]) => {
  assert.ok(['script', 'onlyStrict', 'module'].includes(mode));
  assert.match(path, /^test\/(?:[a-zA-Z0-9_][a-zA-Z0-9_.-]*\/)+[a-zA-Z0-9_][a-zA-Z0-9_.-]*\.js$/);
  assert.ok(!path.endsWith('_FIXTURE.js'));
  pin(path, hash);
  const includes = names.map(name => 'harness/' + name);
  for (const name of includes) assert.ok(Object.hasOwn(lock.includes, name), 'unknown include ' + name);
  return { mode, path, sha256: hash, includes };
});

export const files = [...pins.keys()];

// These flat, one-line fields are checked only for the reviewed digests.
// A new flag, negative case or multiline include list needs fresh review.
export function metadata(bytes, mode, includes) {
  const header = /^\/\*---\r?\n([\s\S]*?)\r?\n---\*\/$/m.exec(bytes.toString('utf8'))?.[1];
  if (!header) return null;
  const fields = header.split(/\r?\n/).filter(line =>
    /^(?:esid|es5id|es6id|flags|features|includes|negative|locale):/.test(line));
  const expected = [];
  if (mode !== 'script') expected.push('flags: [' + mode + ']');
  if (includes.length) {
    const names = includes.map(path => path.slice('harness/'.length));
    expected.push('includes: [' + names.join(', ') + ']');
  }
  const plan = fields.filter(line => /^(flags|includes|negative|locale):/.test(line));
  return plan.length === expected.length && expected.every(line => plan.includes(line)) ? fields : null;
}

export function readCache(root) {
  const verified = new Map();
  const rejected = new Map();
  for (const [path, hash] of pins) {
    const bytes = new Map();
    const { status } = inspect(root, repository, revision, path, hash, bytes);
    if (status === 'verified') verified.set(path, bytes.get(hash));
    else rejected.set(path, status);
  }
  return { verified, rejected };
}

// Concatenate complete verified files. Keep all original bytes including
// line terminators. Observe a final true statement or a module export.
export function assemble(parts, script = false) {
  const boundary = Buffer.from('\n;\n');
  return Buffer.concat([
    ...parts.flatMap(bytes => [bytes, boundary]),
    Buffer.from(script ? 'true;\n' : 'export const __leanerTest262Completed = true;\n'),
  ]);
}
