import assert from 'node:assert/strict';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { checkFiles, checkJavaScriptReport, checkNode, checkRust, checkTraces, embeddedModules } from './baseline/check.mjs';
import javascript from './baseline/javascript.json' with { type: 'json' };
import { sha256 } from './baseline/observe.mjs';
import { compareReports } from './baseline/compare.mjs';
import { capturePair } from './baseline/linux/capture.mjs';
import { checkProofReport, compiledFiles } from './proofs/audit.mjs';
import { claims, challenge } from './proofs/claims.mjs';
import sources from './proofs/sources.json' with { type: 'json' };

test('JavaScript replay requires the installed certificate, all proofs and every comparison', () => {
  const roots = javascript.roots.map(r => r + ' uses #[propext, Quot.sound]');
  const differential = { ...javascript.differential, generated: sha256('generated') };
  const Same = { source: sha256('source'), output: sha256('output') };
  const command = (args, stdout = '') => ({
    lane: 'javascript', args, status: 0, stdoutSha256: sha256(stdout),
  });
  const report = {
    javascript: { roots, differential }, examples: { Same },
    inputs: { 'examples/javascript/same.js': Same.source, 'examples/javascript/Same.lean': Same.output },
    commands: [
      command(['--certify', '--check', '/examples/javascript/same.js', '-o', '/examples/javascript/Same.lean']),
      command(['build', 'JavaScriptProofs']),
      command(['test/javascript-audit.lean'], roots.join('\r\n') + '\r\n'),
      command(['test/javascript/differential.mjs'], JSON.stringify(differential) + '\n'),
    ],
  };
  checkJavaScriptReport(report);
  assert.deepEqual(javascript.roots.filter(r => r.startsWith('Leaner.Source.Local.MappedUnary.')), [
    'Leaner.Source.Local.MappedUnary.parse_iff',
    'Leaner.Source.Local.MappedUnary.certify',
    'Leaner.Source.Local.MappedUnary.Correct.grammar',
    'Leaner.Source.Local.MappedUnary.Correct.call',
    'Leaner.Source.Local.MappedUnary.Correct.twice',
  ]);
  for (const change of [
    r => r.examples.Same.source = sha256('stale'),
    r => r.javascript.roots.pop(),
    r => {
      r.javascript.roots[0] = r.javascript.roots[0].replace('Quot.sound', 'sorryAx');
      r.commands[2] = command(['test/javascript-audit.lean'], r.javascript.roots.join('\n') + '\n');
    },
    r => {
      r.javascript.roots[0] = r.javascript.roots[0].split(' uses ')[0];
      r.commands[2] = command(['test/javascript-audit.lean'], r.javascript.roots.join('\n') + '\n');
    },
    r => r.commands.shift(),
    r => r.commands[2].stdoutSha256 = sha256('missing proof'),
    r => r.commands[3].status = 1,
    r => {
      r.javascript.differential.returns--;
      r.javascript.differential.cases--;
      r.commands[3] = command(['test/javascript/differential.mjs'], JSON.stringify(r.javascript.differential) + '\n');
    },
  ]) {
    const altered = structuredClone(report);
    change(altered);
    assert.throws(() => checkJavaScriptReport(altered));
  }
});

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
  const list = 'modules!["Runtime/Number", "Source/Local",]';
  assert.deepEqual(embeddedModules(list, { [path]: 'digest' }),
    [path, 'Leaner/Source/Local.lean']);
  for (const verifier of ['', declaration + declaration, list + list,
    'modules!["Runtime/Other"]', 'modules!["Source/Local"]']) {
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

test('matching proof reports still need fresh modules, reviewed roots and approved axioms', () => {
  const hash = sha256('synthetic');
  const inputs = { 'test/proofs/Check.lean': hash };
  const tools = { lean: { version: 'lean' }, lake: { version: 'lake' } };
  const proof = {
    kind: 'ProofReport', version: 1, scope: 'generated-definition', status: 'passed',
    anchor: 'SHA-256 of the reviewed Lean sources and matching Lake modules',
    observation: 'Only the quantified Lean property in each statement, conditional on its premises.',
    limits: 'No TypeScript, emitted JavaScript or deployment correspondence.',
    trust: ['Lean 4.19.0 kernel and library', 'Lake', 'Lean elaborator', 'proof audit scripts'],
    replay: 'passed', cleanup: 'passed', freshness: 'passed', errors: [],
    sources, toolchain: { lean: 'lean', lake: 'lake' },
    checkerSha256: hash, challengeSha256: sha256(challenge),
    compiled: Object.fromEntries(compiledFiles.map(file => [file, hash])),
    allowedAxioms: ['propext', 'Classical.choice', 'Quot.sound'],
    requested: claims.map(c => c.name),
    roots: claims.map(c => ({ ...c, status: 'passed', typeSha256: hash,
      assumptions: c.statement.split(' → ').slice(0, -1)
        .map(statement => ({ statement, disposition: 'external' })),
      axioms: ['propext'], dependencies: ['Quota.grant'] })),
  };
  const commandsFor = p => [{ lane: 'proofs', stdoutSha256: sha256(JSON.stringify(p) + '\n') }];
  const commands = commandsFor(proof);
  checkProofReport({ proof, inputs, tools, commands });
  const mismatched = structuredClone(proof);
  mismatched.roots[0].typeSha256 = sha256('other');
  assert.throws(() => checkProofReport({ proof: mismatched, inputs, tools, commands }));
  for (const change of [
    p => p.roots[0].axioms.push('unapproved'), p => p.allowedAxioms.push('unapproved'),
    p => p.roots[0].module = 'Numbers', p => p.roots[0].statement = 'True',
    p => p.roots[0].assumptions = null, p => p.roots[0].dependencies = null,
    p => p.roots[0].assumptions = [], p => p.roots[0].dependencies = [],
    p => delete p.trust, p => delete p.limits,
    p => p.roots.pop(), p => p.freshness = 'failed', p => p.errors.push('replay failed'),
    p => p.compiled = {}, p => p.compiled['Quota.olean'] = '', p => p.sources = {},
    p => p.checkerSha256 = sha256('other'), p => p.challengeSha256 = hash,
    p => p.toolchain.lean = 'other',
  ]) {
    const altered = structuredClone(proof);
    change(altered);
    assert.throws(() => checkProofReport({
      proof: altered, inputs, tools, commands: commandsFor(altered),
    }), String(change));
  }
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
