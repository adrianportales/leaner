import assert from 'node:assert/strict';
import { readdirSync, readFileSync } from 'node:fs';
import { join } from 'node:path';
import { digestFile, sha256 } from './observe.mjs';
import javascript from './javascript.json' with { type: 'json' };

export function checkJavaScriptReport({ examples, inputs, commands, javascript: { roots, differential } }) {
  const source = 'examples/javascript/same.js';
  const target = 'examples/javascript/Same.lean';
  const Same = examples.Same;
  assert.match(Same.source, /^[a-f0-9]{64}$/);
  assert.match(Same.output, /^[a-f0-9]{64}$/);
  assert.deepEqual(Same, { source: inputs[source], output: inputs[target] });
  // Require the audited axiom list even when two reports agree on the
  // names and both have matching stdout hashes.
  assert.deepEqual(roots.map(line => {
    const audit = /^(\S+) uses #\[([^\]\r\n]*)\]$/.exec(line);
    assert.ok(audit, 'malformed JavaScript proof audit line');
    const axioms = audit[2] === '' ? [] : audit[2].split(', ');
    for (const axiom of axioms) {
      assert.ok(['propext', 'Quot.sound', 'Classical.choice'].includes(axiom),
        'unapproved axiom for ' + audit[1] + ': ' + axiom);
    }
    return audit[1];
  }), javascript.roots);
  const { generated, ...fixed } = differential;
  assert.match(generated, /^[a-f0-9]{64}$/);
  assert.deepEqual(fixed, javascript.differential);
  const js = commands.filter(c => c.lane === 'javascript' && c.status === 0);
  assert.ok(js.some(({ args }) => args.includes('--certify') && args.includes('--check') &&
    args.some(s => s.replaceAll('\\', '/').endsWith('/' + source)) &&
    args.some(s => s.replaceAll('\\', '/').endsWith('/' + target))));
  assert.ok(js.some(c => c.args.includes('JavaScriptProofs') && c.args.includes('build')));
  assert.ok(js.some(c => c.args.includes('test/javascript-audit.lean') &&
    ['\n', '\r\n'].some(eol => c.stdoutSha256 === sha256(roots.join(eol) + eol))));
  assert.ok(js.some(c => c.args.includes('test/javascript/differential.mjs') &&
    c.stdoutSha256 === sha256(JSON.stringify(differential) + '\n')));
}

export function checkFiles(root, pins) {
  assert.ok(Object.keys(pins).length, 'empty file selection');
  for (const [file, expected] of Object.entries(pins)) {
    assert.equal(digestFile(join(root, file)), expected, 'digest mismatch for ' + file);
  }
}

export function checkNode(tap) {
  const counts = {};
  for (const key of ['tests', 'pass', 'fail', 'cancelled', 'skipped', 'todo']) {
    const matches = [...tap.matchAll(new RegExp('^# ' + key + ' (\\d+)$', 'gm'))];
    assert.equal(matches.length, 1, 'missing or duplicate Node summary for ' + key);
    counts[key] = Number(matches[0][1]);
  }
  assert.ok(counts.tests > 0, 'empty Node selection');
  assert.equal(counts.tests, counts.pass);
  for (const key of ['fail', 'cancelled', 'skipped', 'todo']) assert.equal(counts[key], 0, key);
  return counts;
}

export function checkRust(stdout) {
  let passed = 0;
  for (const result of stdout.matchAll(/^test result: (.+)$/gm)) {
    const ok = /^ok\. (\d+) passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;/.exec(result[1]);
    assert.ok(ok, result[1]);
    passed += Number(ok[1]);
  }
  assert.ok(passed > 0, 'empty Rust selection');
  return passed;
}

export function readTraces(dir) {
  return Object.fromEntries(readdirSync(dir).sort().map(file => {
    const rows = readFileSync(join(dir, file), 'utf8').trimEnd().split('\n').map(JSON.parse);
    return [file.replace(/\.test\.mjs\.jsonl$/, ''), rows];
  }));
}

export function summarize(rows) {
  return {
    calls: rows.length,
    diagnostics: rows.flatMap(row => row.diagnostics ?? []).map(([code, l, c]) => code + '@' + l + ':' + c),
    sha256: sha256(JSON.stringify(rows)),
  };
}

export function checkTraces(traces, expected, platform = process.platform) {
  assert.ok(Object.keys(expected).length, 'empty fixture selection');
  assert.deepEqual(Object.keys(traces).sort(), Object.keys(expected).sort(), 'fixture suite inventory');
  for (const [suite, pin] of Object.entries(expected)) {
    let rows = traces[suite];
    assert.ok(rows?.length, 'missing fixture suite ' + suite);
    // Unix has one extra hard-link case. Check it separately from the common digest.
    if (suite === 'cli' && platform !== 'win32') {
      const links = rows.filter(r => r.args.includes('alias.lean'));
      assert.deepEqual(links.map(r => [r.status, r.diagnostics]), [[2, [['CLI_IO', 1, 1]]]]);
      rows = rows.filter(r => !links.includes(r));
    }
    assert.deepEqual(summarize(rows), pin, 'fixture mismatch for ' + suite);
  }
}

export function embeddedModules(verifier, sources) {
  const modules = [...verifier.matchAll(/include_str!\("\.\.\/(Leaner\/Runtime\/[^"]+\.lean)"\)/g)]
    .map(m => m[1]);
  const embedded = [...verifier.matchAll(/modules!\[([^\]]*)\]/g)]
    .flatMap(m => [...m[1].matchAll(/"([^"]+)"/g)].map(item => 'Leaner/' + item[1] + '.lean'));
  modules.push(...embedded.filter(p => p.startsWith('Leaner/Runtime/')));
  const pinned = Object.keys(sources).filter(p => p.startsWith('Leaner/Runtime/'));
  assert.ok(pinned.length > 0, 'empty runtime');
  assert.deepEqual([...modules].sort(), pinned.sort(), 'embedded runtime inventory');
  return [...modules, ...embedded.filter(p => !p.startsWith('Leaner/Runtime/'))];
}
