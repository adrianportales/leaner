import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import test from 'node:test';
import ts from 'typescript';
import { compile, translate, verify } from './support.mjs';
import { admit, claimReport, digest, validateProfile, validateReport } from '../tests/claims/check.mjs';

const read = name => readFileSync(new URL('../' + name, import.meta.url), 'utf8');
const fixture = name => read('tests/claims/' + name);
const profileBytes = read('specs/coverage/profile.json');
const profile = JSON.parse(profileBytes);
const claim = JSON.parse(fixture('claim.json'));
const source = fixture('Boolean.ts');
const js = fixture('Boolean.js');
const entry = { module: 'Boolean.js', export: 'negate', target: 'Boolean.negate', numbers: 'js' };
const trial = { entry, source, js, args: [false] };
const expected = [[false, true, false], [true, false, true]];

function emit(text) {
  return ts.transpileModule(text, { compilerOptions: {
    strict: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
    newLine: ts.NewLineKind.LineFeed,
  } }).outputText;
}

test('profile matches the pinned checker, declarations, adapter and Lean toolchain', () => {
  validateProfile(profile, claim);
  assert.equal(digest(profileBytes), claim.dependencies.profileSha256);
  const { typescript, lean, adapterSha256 } = profile.versions;
  assert.equal(ts.version, typescript.version);
  assert.equal(read('lean-toolchain').trim(), 'leanprover/lean4:v' + lean);
  assert.equal(digest(read('src/typescript.cjs')), adapterSha256);
  const lib = dirname(fileURLToPath(import.meta.resolve('typescript')));
  for (const [name, hash] of Object.entries(typescript.sha256)) {
    assert.equal(digest(readFileSync(join(lib, name))), hash, name);
  }
});

test('missing prerequisites, additional rows and stronger evidence are rejected', () => {
  for (const mutate of [
    p => p.rows[1].requires.pop(),
    p => p.rows.push(p.rows[0]),
    p => p.rows.pop(),
    p => { p.rows[0].ceiling = 'translation-proof'; },
  ]) {
    const changed = structuredClone(profile);
    mutate(changed);
    assert.throws(() => validateProfile(changed, claim));
  }
});

test('the pinned module initializes and returns the independent two-call truth table', async () => {
  assert.equal(emit(source), js);
  assert.deepEqual(claim.entry, entry);
  for (const [input] of expected) assert.equal(admit({ ...trial, args: [input] }), 'admitted');
  // Execute only the reviewed bytes after admission. Translation itself never runs input.
  const module = await import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'));
  assert.deepEqual(Object.keys(module), ['negate']);
  const { negate } = module;
  for (const [input, first, second] of expected) {
    const actual = negate(input);
    assert.equal(actual, first);
    assert.equal(negate(actual), second);
  }
});

test('capturing a mutable cell is a language-profile rejection even with the same return values', () => {
  const captured = fixture('Captured.ts');
  assert.equal(admit({ ...trial, source: captured, js: emit(captured) }), 'language-profile-rejection');
  const result = compile(captured);
  assert.equal(result.ok, false);
  const { code, line, column } = result.diagnostics[0];
  assert.deepEqual({ code, line, column }, { code: 'L100', line: 1, column: 1 });
});

test('arguments outside the relation are refused before JavaScript can coerce them', () => {
  for (const args of [[1], ['false'], [null], [{}], [], [true, true]]) {
    assert.equal(admit({ ...trial, args }), 'input-outside-domain');
  }
});

test('changing the entry or bytes makes the claim stale', () => {
  for (const change of [{ module: 'Other.js' }, { export: 'other' }, { target: 'Other.negate' }, { numbers: 'int' }]) {
    assert.equal(admit({ ...trial, entry: { ...entry, ...change } }), 'stale-claim');
  }
  assert.equal(admit({ ...trial, js: js + '\n' }), 'stale-claim');
  assert.equal(admit({ ...trial, source: source + '\n' }), 'stale-claim');
});

test('extra statements, side effects and changed return expressions violate the first fragment', () => {
  for (const replacement of ['return value;', 'globalThis.x = 1; return !value;', 'log(); return !value;']) {
    assert.equal(admit({ ...trial, js: js.replace('return !value;', replacement) }), 'language-profile-rejection');
  }
});

test('the evidence report separates comparisons and elaboration from the requested proof', () => {
  for (const status of ['passed', 'failed', 'skipped', 'blocked']) {
    const report = claimReport({ elaboration: status, comparison: status });
    validateReport(report);
    assert.equal(report.translation, 'blocked');
    assert.equal(report.elaboration, status);
    assert.equal(report.comparison, status);
    assert.throws(() => validateReport({ ...report, translation: 'proved' }));
    assert.throws(() => validateReport({ ...report, theorem: 'Boolean.negate' }));
    report.entry.export = 'sibling';
    assert.throws(() => validateReport(report));
  }
  assert.throws(() => claimReport({ elaboration: 'passed', comparison: 'proved' }));
});

test('Lean checks only generated-definition results for the two calls', t => {
  const lean = translate(source, { namespace: 'Boolean', numbers: 'js' });
  assert.equal(digest(lean), claim.dependencies.targetSha256, 'stale Lean target');
  const examples = expected.flatMap(([input, first, second]) => [
    'example : Boolean.negate ' + input + ' = ' + first + ' := by decide',
    'example : Boolean.negate (Boolean.negate ' + input + ') = ' + second + ' := by decide',
  ]);
  verify(t, [lean, ...examples].join('\n'));
});

test('the strict source machine agrees with the generated function on the pinned JS bytes', t => {
  const bytes = readFileSync(new URL('../tests/claims/Boolean.js', import.meta.url));
  assert.equal(digest(bytes), claim.dependencies.moduleSha256);
  const lean = translate(source, { namespace: 'Boolean', numbers: 'js' });
  assert.equal(digest(lean), claim.dependencies.targetSha256);
  const log = verify(t, [
    'import Leaner.Source', lean,
    'def jsBytes : List UInt8 := [' + bytes.join(',') + ']',
    fixture('Boolean.lean'),
  ].join('\n'));
  if (log !== null) assert.equal(log.trim(), "'modeled_calls' depends on axioms: [propext, Quot.sound]");
});
