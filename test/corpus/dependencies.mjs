import assert from 'node:assert/strict';
import { posix, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { cases } from './inventory.mjs';
import { verifyCache } from './verify-cache.mjs';

// These line checks apply only to the reviewed hashes. They do not parse
// general YAML or discover arbitrary JS dependencies.
const reviewed = 'dee136eb5cf2c61cdd25f55cd8a1ee488adddd81aa16cf525beb653359116c9a';

export function checkTest262(c, files) {
  const path = c.original.path;
  const source = files.get(path);
  const header = /^\/\*---\n([\s\S]*?)\n---\*\/$/m.exec(source)?.[1];
  assert.ok(header, path);
  const metadata = header.split('\n').filter(line =>
    /^(es5id|es6id|esid|flags|includes|negative|  phase|  type|features|locale):/.test(line));
  const dependencies = ['harness/assert.js', 'harness/sta.js'];
  const modes = c.variants.map(v => v.mode);
  assert.deepEqual(modes, c.options === 'module' ? ['module'] : ['sloppy', 'strict']);
  if (c.options === 'module') {
    assert.deepEqual(metadata, ['esid: ' + c.clause, 'negative:', '  phase: resolution',
      '  type: SyntaxError', 'flags: [module]']);
    assert.deepEqual(c.expected, { phase: 'resolution', error: 'SyntaxError', evaluated: false });
    const fixture = path.replace(/\.js$/, '_FIXTURE.js');
    const edge = to => "export { x } from './" + posix.basename(to) + "';";
    assert.ok(source.includes('$DONOTEVALUATE();') && source.includes(edge(fixture)), path);
    assert.ok(files.get(fixture)?.includes(edge(path)), fixture);
    dependencies.push(fixture);
  } else if (c.options === 'async') {
    assert.deepEqual(metadata, ['es6id: ' + c.clause, 'flags: [async]']);
    assert.deepEqual(c.expected, { phase: 'runtime', result: '$DONE' });
    assert.ok(source.includes('$DONE();'), path);
    dependencies.push('harness/doneprintHandle.js');
  } else {
    assert.equal(c.options, 'default');
    assert.deepEqual(metadata, ['es5id: ' + c.clause]);
    assert.deepEqual(c.expected, { phase: 'runtime', result: 'normal' });
    const checks = source.split('\n').flatMap((line, i) => line.startsWith('//CHECK#') ? [[i + 1, line]] : []);
    assert.deepEqual(checks, c.checkLines.map((n, i) => [n, '//CHECK#' + (i + 1)]), path);
  }
  assert.deepEqual(c.dependencies.map(d => d.path), dependencies, path);
  return { path, modes, metadata, dependencies };
}

export function review(root) {
  const bytes = new Map();
  const { status, selectionSha256, counts, files, execution } = verifyCache(root, bytes);
  const report = { kind: 'CorpusDependencyReview', version: 1, selectionSha256, status, counts, execution };
  if (status !== 'verified') return report;
  if (selectionSha256 !== reviewed || counts.total !== 24) {
    return { ...report, status: 'failed', error: 'Changed selection requires dependency review' };
  }
  const text = repository => new Map(files.filter(f => f.repository === repository)
    .map(f => [f.path, bytes.get(f.sha256).toString('utf8')]));
  const test262 = text('tc39/test262');
  const ts = text('microsoft/TypeScript');
  const node = text('nodejs/node');
  const gap = (files, importer, line, request) => {
    assert.ok(files.get(importer).split('\n')[line - 1].includes(request), importer + ':' + line);
    return { importer, line, request };
  };
  try {
    const seeds = cases.filter(c => c.repository === 'tc39/test262' && c.kind === 'test');
    assert.equal(seeds.length, 6);
    const fixtures = seeds.map(c => checkTest262(c, test262));
    assert.ok(test262.get('harness/sta.js').includes('function $DONOTEVALUATE()'));
    assert.ok(test262.get('harness/doneprintHandle.js').includes('print(msg);'));
    const harness = 'src/harness/harnessIO.ts';
    const gaps = [
      gap(ts, 'src/testRunner/compilerRunner.ts', 12, './_namespaces/Harness.js'),
      gap(ts, harness, 1, 'diff'),
      gap(ts, harness, 4, './_namespaces/compiler.js'),
      gap(ts, harness, 245, 'lib.es5.d.ts'),
      gap(node, 'test/common/index.js', 37, './tmpdir'),
    ];
    return { ...report, test262: fixtures, unresolvedExamples: gaps };
  } catch (error) {
    return { ...report, status: 'failed', error: error.message };
  }
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 3 || !process.argv[2]) {
    console.error('Usage: node test/corpus/dependencies.mjs <cache-directory>');
    process.exitCode = 2;
  } else {
    const report = review(resolve(process.argv[2]));
    console.log(JSON.stringify(report, null, 2));
    if (report.status !== 'verified') process.exitCode = 1;
  }
}
