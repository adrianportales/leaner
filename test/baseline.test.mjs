import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { checkFiles, checkNode, checkRust, checkTraces, embeddedModules } from './baseline/check.mjs';
import { sha256 } from './baseline/observe.mjs';
import { compareReports } from './baseline/compare.mjs';
import { capturePair } from './baseline/linux/capture.mjs';

test('a successful process alone is insufficient for either test lane', () => {
  const tap = n => '# tests ' + n + '\n# pass ' + n + '\n# fail 0\n# cancelled 0\n# skipped 0\n# todo 0\n';
  assert.equal(checkNode(tap(2)).pass, 2);
  for (const log of ['', tap(0), tap(2).replace('skipped 0', 'skipped 1'), tap(2).slice(0, -5)]) {
    assert.throws(() => checkNode(log));
  }
  const rust = 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;';
  assert.equal(checkRust(rust), 1);
  for (const log of ['', rust.replace('1 passed', '0 passed'), rust.replace('0 ignored', '1 ignored')]) {
    assert.throws(() => checkRust(log));
  }
});

test('a changed runtime, stale example or wrong checker fails its byte check', t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-digests-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  for (const file of ['Arithmetic.lean', 'Numbers.lean', 'typescript.js']) {
    const pins = { [file]: sha256('expected') };
    writeFileSync(join(dir, file), 'expected');
    checkFiles(dir, pins);
    writeFileSync(join(dir, file), 'expected\n');
    assert.throws(() => checkFiles(dir, pins), /digest mismatch/);
  }
});

test('a shifted diagnostic, omitted case or different Lean bytes breaks the fixture baseline', () => {
  const records = [{ status: 1, diagnostics: [['L100', 2, 3]] }, { status: 0, stdout: sha256('ok') }];
  const expected = { sample: { calls: 2, diagnostics: ['L100@2:3'], sha256: sha256(JSON.stringify(records)) } };
  checkTraces({ sample: records }, expected);
  assert.throws(() => checkTraces({}, expected));
  assert.throws(() => checkTraces({ sample: records, extra: records }, expected));
  assert.throws(() => checkTraces({ sample: records.slice(1) }, expected));
  const shifted = structuredClone(records);
  shifted[0].diagnostics[0][2]++;
  assert.throws(() => checkTraces({ sample: shifted }, expected));
  records[1].stdout = sha256('unexpected');
  assert.throws(() => checkTraces({ sample: records }, expected));
});

test('the CLI must embed the complete pinned runtime', () => {
  const path = 'Leaner/Runtime/Number.lean';
  const declaration = 'include_str!("../' + path + '")';
  assert.deepEqual(embeddedModules(declaration, { [path]: 'digest' }), [path]);
  for (const verifier of ['', declaration + declaration]) {
    assert.throws(() => embeddedModules(verifier, { [path]: 'digest' }));
  }
});

test('reproduction requires two distinct, complete reports from clean trees', () => {
  const a = { id: 'a', kind: 'BaselineReport', version: 1, status: 'passed', dirty: false };
  const b = { ...a, id: 'b' };
  assert.throws(() => compareReports(a, a), /same run/);
  assert.throws(() => compareReports({ ...a, status: 'incomplete' }, b), /unsuccessful/);
  assert.throws(() => compareReports({ ...a, dirty: true }, b), /uncommitted/);
  assert.throws(() => compareReports(a, b), /missing lane/);
});

test('an interrupted worker keeps its log and both failures surface together', async t => {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-pair-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  writeFileSync(join(dir, 'source.bundle'), 'fixture');
  const scripts = {
    first: 'console.error("setup failed"); process.exitCode = 2',
    second: 'console.error("audit failed"); console.log(JSON.stringify({status:"failed"})); process.exitCode = 1',
  };
  await assert.rejects(capturePair(dir, process.execPath, label => ['-e', scripts[label]]), error => {
    assert.match(error.message, /first.*2.*second.*1/s);
    return true;
  });
  assert.match(readFileSync(join(dir, 'first.log'), 'utf8'), /setup failed/);
  assert.match(readFileSync(join(dir, 'second.log'), 'utf8'), /audit failed/);
  assert.equal(existsSync(join(dir, 'first.json')), false);
  assert.equal(JSON.parse(readFileSync(join(dir, 'second.json'))).status, 'failed');
});
