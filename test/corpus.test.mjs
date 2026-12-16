import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';
import { cases, account, inventory, paths } from './corpus/inventory.mjs';
import { compare, trace } from './workers/observe.mjs';
import { probe } from './workers/run.mjs';

test('W03 locks all seed inputs, their harnesses and independent expectations', () => {
  assert.equal(cases.length, 11);
  assert.equal(new Set(cases.map(c => c.id)).size, cases.length);
  for (const c of cases) {
    assert.match(c.revision, /^[a-f0-9]{40}$/);
    assert.equal(c.profile, 'pure-m0-v1');
    assert.ok(c.selection && c.expected.phase && c.clause && c.notice);
    for (const file of [c.original, c.license, ...c.dependencies]) {
      assert.ok(file.path);
      assert.match(file.sha256, /^[a-f0-9]{64}$/);
    }
    assert.throws(() => { c.expected.phase = 'wrong'; }, TypeError);
  }
  assert.equal(inventory.status, 'blocked');
  assert.equal(inventory.upstream.passed, 0);
  assert.equal(inventory.upstream.missing, 15);
  assert.equal(inventory.upstream.files, 10);
  assert.equal(inventory.upstream.completeFiles, 0);
  assert.equal(inventory.digest, 'dee136eb5cf2c61cdd25f55cd8a1ee488adddd81aa16cf525beb653359116c9a');
});

test('ordinary scripts need both variants and a partial run completes no file', () => {
  const variants = cases.find(c => c.original.path.endsWith('T8.js')).variants;
  assert.deepEqual(variants.map(v => v.mode), ['sloppy', 'strict']);
  const pass = variants.map(v => ({ id: v.id, status: 'pass' }));
  assert.deepEqual(account(variants, pass.slice(0, 1)), {
    files: 1, completeFiles: 0, applicable: 2, missing: 1, passed: 1, complete: false,
  });
  assert.equal(account(variants, pass).complete, true);
  assert.equal(account([], []).complete, false);
  assert.throws(() => account(variants, [pass[0], pass[0]]), /duplicate/);
  assert.throws(() => account(variants, [{ id: 'unknown', status: 'pass' }]), /unknown/);
  assert.throws(() => account(variants, [{ ...pass[0], status: 'maybe' }]), /status/);
  for (const status of ['skipped', 'unsupported', 'mismatch', 'harness-failure',
    'reference-failure', 'exhausted', 'quarantined']) {
    assert.equal(account(variants, [pass[0], { ...pass[1], status }]).complete, false);
  }
});

test('harness data and derived controls cannot raise upstream coverage', () => {
  const table = cases.find(c => c.kind === 'data');
  assert.equal(table.variants.length, 0);
  assert.deepEqual(table.deferred, { index: 20, reason: 'undefined requires coercion' });
  assert.deepEqual(cases.flatMap(c => c.checkLines?.length ?? []), [4, 6, 5, 8]);
  assert.equal(paths.length, 4);
  for (const lane of paths.slice(1)) {
    assert.equal(lane.plannedVectors, 133);
    assert.equal(lane.executed, 0);
    assert.throws(() => account(cases.flatMap(c => c.variants),
      [{ id: lane.id, status: 'pass' }]), /unknown/);
  }
});

test('capture parses the synthetic package without running its hooks or initializer', t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-π-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const file = name => join(dir, name);
  const hook = "node -e \"require('node:fs').writeFileSync('hook', 'ran')\"";
  const manifest = JSON.stringify({ scripts: { postinstall: hook } });
  const source = "import { writeFileSync } from 'node:fs';\n" +
    "writeFileSync(" + JSON.stringify(file('init')) + ", 'ran');\nexport const x = 1;";
  writeFileSync(file('package.json'), manifest);
  assert.equal(probe('capture', dir).status, 'missing-file');
  writeFileSync(file('index.ts'), source);
  writeFileSync(file('private'), 'canary');
  assert.deepEqual(probe('capture', dir), {
    status: 'ok', version: '5.9.3', scripts: 1, statements: 3,
    read: 'ERR_ACCESS_DENIED', write: 'ERR_ACCESS_DENIED',
  });
  for (const name of ['hook', 'init', 'write']) assert.equal(existsSync(file(name)), false);
  assert.equal(readFileSync(file('package.json'), 'utf8'), manifest);
  assert.equal(readFileSync(file('index.ts'), 'utf8'), source);
  writeFileSync(file('index.ts'), 'export const = ;');
  assert.equal(probe('capture', dir).status, 'parse-failure');
  writeFileSync(file('index.ts'), Buffer.from([0xff]));
  assert.equal(probe('capture', dir).status, 'malformed');
  writeFileSync(file('index.ts'), Buffer.alloc(65537));
  assert.equal(probe('capture', dir).status, 'oversize');
});

test('workers discard environment and globals and classify failures before matching', t => {
  const previous = process.env.LEANER_PROBE_ENV;
  t.after(() => {
    if (previous === undefined) delete process.env.LEANER_PROBE_ENV;
    else process.env.LEANER_PROBE_ENV = previous;
  });
  process.env.LEANER_PROBE_ENV = 'canary';
  for (const [action, status] of Object.entries({
    leak: 'leaked-global', fresh: 'ok', harness: 'missing-harness',
    suppressed: 'async-timeout', crash: 'worker-crash', uncaught: 'worker-crash',
    extra: 'extra-output', noisy: 'output-limit', truncated: 'malformed-output',
  })) assert.deepEqual(probe(action), { status }, action);
});

test('a negative must match the phase, constructor and absence of evaluation', () => {
  const expected = cases.find(c => c.expected.error).expected;
  const result = { phase: 'resolution', error: 'SyntaxError', evaluated: false };
  assert.equal(compare(expected, result), 'pass');
  for (const mutation of [{ phase: 'runtime' }, { error: 'TypeError' }, { evaluated: true }]) {
    assert.equal(compare(expected, { ...result, ...mutation }), 'mismatch');
  }
  const async = cases.find(c => c.options === 'async').expected;
  const { status, ...completion } = probe('async');
  assert.equal(status, 'ok');
  assert.equal(compare(async, completion), 'pass');
  assert.equal(compare(async, { phase: 'runtime' }), 'mismatch');
  assert.equal(compare(async, { phase: 'runtime', result: '$DONE(error)' }), 'mismatch');
});

test('explicit observations preserve aliases, hidden writes, errors and both zeros', () => {
  let reads = 0;
  const target = { get field() { reads++; } };
  const error = new Error('sentinel');
  const actual = trace(record => {
    record('alias', target);
    Object.defineProperty(target, 'hidden', { value: -0 });
    record('write', target, target.hidden);
    record('before-throw', error);
    throw error;
  });
  assert.equal(reads, 0);
  const expected = [
    ['alias', { ref: 0 }], ['write', { ref: 0 }, { number: '8000000000000000' }],
    ['before-throw', { ref: 1 }], ['throw', { ref: 1 }],
  ];
  assert.equal(compare(expected, actual), 'pass');
  assert.deepEqual(trace(record => record('numbers', 0, NaN)),
    [['numbers', { number: '0000000000000000' }, { number: 'NaN' }]]);
  for (const mutate of [
    events => { events[1][1].ref = 2; }, events => { events.splice(1, 1); },
    events => { events[1][2].number = '0000000000000000'; }, events => events.pop(),
  ]) {
    const changed = structuredClone(actual);
    mutate(changed);
    assert.equal(compare(expected, changed), 'mismatch');
  }
});
