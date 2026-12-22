// Static reconstruction for three reviewed SU-04 seeds only. Neither a compiler
// nor any code from the cache is loaded. Reports omit all source text.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { posix, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { cases } from './inventory.mjs';
import { verifyCache } from './verify-cache.mjs';

const selection = 'dee136eb5cf2c61cdd25f55cd8a1ee488adddd81aa16cf525beb653359116c9a';
const reviewed = {
  preserveConstEnums: {
    directive: '// @preserveConstEnums: true',
    unit: 'ab1273cc82814dea9e02327004598979c6e4f00e40dca53dbf3c1934f85a1e45',
    javascript: '4fe487438e6a461f4a7e6e44bd59508d42fe641719f68d6b3a4cbea1643995de',
  },
  constEnums: {
    unit: 'e844d7b042c18a6a83698248a504086fbc1875c08e91c70e582d6e0b2da98aca',
    javascript: '5424dad13dde68e724c43785d0f8c7818d0f9dbc6509cc3c7821fab2c7efd9a0',
  },
  constEnumErrors: {
    directive: '// @lib: es5',
    unit: 'e0e221ff111337118b0e92090e4144ee8dfd3246b3b52606b6b1759b2a57f049',
    diagnostics: '502fc11ad5912f5f891d0f74532c22e1665c26dd76507a87c279442e2a09c9a3',
  },
};

const hash = text => createHash('sha256').update(text).digest('hex');
const identify = (path, text) => ({ path, bytes: Buffer.byteLength(text), sha256: hash(text) });

// harnessIO.ts:535–712. These records contain only single-line errors.
// Reconcile the summary with every annotated line and underline in order.
function diagnostics(name, unit, baseline) {
  const parts = baseline.split('\r\n\r\n\r\n');
  assert.equal(parts.length, 2);
  const errors = parts[0].split('\r\n').map(line => {
    const match = /^(\w+\.ts)\(([1-9]\d*),([1-9]\d*)\): error TS([1-9]\d*): (.+)$/.exec(line);
    assert.ok(match && match[1] === name + '.ts');
    return { row: +match[2], col: +match[3], code: +match[4], message: match[5] };
  });
  const body = parts[1].split('\r\n');
  assert.equal(body[0], '==== ' + name + '.ts (' + errors.length + ' errors) ====');
  let cursor = 1;
  let count = 0;
  let offset = 0;
  for (const [index, line] of unit.split('\n').entries()) {
    assert.equal(body[cursor++], '    ' + line);
    while (errors[count]?.row === index + 1) {
      const error = errors[count++];
      const mask = /^    ( *)(~+)$/.exec(body[cursor++]);
      assert.ok(mask && mask[1].length === error.col - 1 && mask[1].length + mask[2].length <= line.length);
      assert.equal(body[cursor++], '!!! error TS' + error.code + ': ' + error.message);
      error.start = offset + mask[1].length;
      error.length = mask[2].length;
    }
    offset += line.length + 1;
  }
  assert.equal(count, errors.length);
  assert.equal(cursor, body.length);
  return { sha256: hash(JSON.stringify(errors)), spans: errors.map(({ message, ...span }) => span) };
}

// harnessIO.ts:1308–1388 splits the raw input into virtual units. These
// three have one root, no symlinks, no subfiles and at most one directive.
function virtualSource(name, source) {
  assert.ok(Object.hasOwn(reviewed, name));
  const { directive } = reviewed[name];
  const lines = source.split('\r\n');
  if (directive) assert.equal(lines.shift(), directive);
  assert.ok(lines[0] && lines.every(line => !/[\r\n]|^\/\/\s*@/.test(line)));
  return lines.join('\n');
}

export function pinnedUnit(name, text) {
  return typeof text === 'string' && Object.hasOwn(reviewed, name) && hash(text) === reviewed[name].unit;
}

export function inspectSeed(name, source, baseline) {
  const text = virtualSource(name, source);
  const unit = identify(name + '.ts', text);
  if (name === 'constEnumErrors') return { unit, diagnostics: diagnostics(name, text, baseline) };

  // harnessIO.ts:966–1059. Only the embedded source uses LF.
  const header = '//// [tests/cases/compiler/' + unit.path + '] ////\r\n\r\n' +
    '//// [' + unit.path + ']\r\n' + text + '\r\n\r\n//// [' + name + '.js]\r\n';
  assert.ok(baseline.startsWith(header));
  const js = baseline.slice(header.length);
  assert.ok(js.endsWith('\r\n') && js.trim() && !js.includes('//// ['));
  assert.doesNotMatch(js.replaceAll('\r\n', ''), /[\r\n]/);
  const javascript = identify(name + '.js', js);
  if (name === 'preserveConstEnums') {
    const reverseWrite = /^ +(\w+)\[\1\["(\w+)"\] = 1\] = "\2";$/gm;
    javascript.reverseKeyOneWrites = [...js.matchAll(reverseWrite)].length;
  } else {
    const labels = [...js.matchAll(/^ +case -?\d+ \/\* (.+) \*\/:/gm)];
    javascript.inlinedCases = labels.length;
    javascript.escapedTerminators = labels.filter(match => match[1].includes('*_/')).length;
  }
  return { unit, javascript };
}

// Expose only verified virtual inputs to the separate compile-only control.
export function review(root, units) {
  const bytes = new Map();
  const { status, selectionSha256, counts, execution } = verifyCache(root, bytes);
  const report = { kind: 'TypeScriptBaselineReview', version: 1, selectionSha256, status, counts, execution };
  if (status !== 'verified') return report;
  const controls = cases.filter(c => c.clause === 'SU-04');
  if (selectionSha256 !== selection || controls.length !== 3) {
    return { ...report, status: 'failed', error: 'Changed selection requires baseline review' };
  }
  const seeds = [];
  for (const c of controls) {
    const name = posix.basename(c.original.path, '.ts');
    const baseline = c.dependencies.at(-1);
    try {
      const seed = inspectSeed(name, bytes.get(c.original.sha256).toString(), bytes.get(baseline.sha256).toString());
      assert.equal(seed.unit.sha256, reviewed[name].unit);
      if (seed.diagnostics) {
        assert.equal(seed.diagnostics.sha256, reviewed[name].diagnostics);
        assert.equal(seed.diagnostics.spans.length, 16);
      } else {
        assert.equal(seed.javascript.sha256, reviewed[name].javascript);
        if (name === 'preserveConstEnums') assert.equal(seed.javascript.reverseKeyOneWrites, 2);
        else {
          assert.equal(seed.javascript.inlinedCases, 38);
          assert.equal(seed.javascript.escapedTerminators, 1);
        }
      }
      seeds.push({ id: c.id, options: c.options, source: c.original, baseline, ...seed });
    } catch {
      return { ...report, status: 'failed', error: 'Unexpected baseline structure or digest for ' + name };
    }
  }
  if (units) {
    for (const { source, unit } of seeds) {
      const name = posix.basename(unit.path, '.ts');
      units[unit.path] = virtualSource(name, bytes.get(source.sha256).toString());
    }
  }
  return { ...report, seeds };
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length > 3 || process.argv[2] === '') {
    console.error('Usage: node test/corpus/typescript-baselines.mjs [cache-directory]');
    process.exitCode = 2;
  } else {
    const report = review(resolve(process.argv[2] ?? 'target/corpus-cache'));
    console.log(JSON.stringify(report, null, 2));
    if (report.status !== 'verified') process.exitCode = 1;
  }
}
