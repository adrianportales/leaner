import { createHash } from 'node:crypto';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import sources from './sources.json' with { type: 'json' };

const profile = 'pure-m0-v1';
const adapter = 'w03-v1';
const script = ['sloppy', 'strict'];
const harness = ['harness/assert.js', 'harness/sta.js'];
const v8 = 'V8 project authors, 2016, BSD';

function freeze(value) {
  if (value && typeof value === 'object') {
    for (const item of Object.values(value)) freeze(item);
    Object.freeze(value);
  }
  return value;
}

// CaseRecord identifies whole upstream tests. An execution requires additional
// artifact, host and environment locks before these candidates can be admitted.
function record(suite, path, modes, dependencies, metadata) {
  const { repository, revision, license, files } = sources[suite];
  const file = path => ({ path, sha256: files[path] });
  const id = repository + '@' + revision + '/' + path;
  return {
    id, profile, repository, revision, kind: 'test', original: file(path),
    license: file(license), dependencies: dependencies.map(file), ...metadata,
    variants: modes.map(mode => ({
      id: [id, 'whole', mode, metadata.options, metadata.environment, 'upstream', adapter].join('#'),
      originalId: id, mode,
    })),
  };
}

function compiler(name, options, oracle, selection) {
  return record('TS', 'tests/cases/compiler/' + name + '.ts', ['compiler'], [
    'src/testRunner/compilerRunner.ts', 'src/harness/harnessIO.ts',
    'tests/baselines/reference/' + oracle,
  ], {
    options, selection, environment: 'TypeScript-5.9.3', clause: 'SU-04',
    notice: 'Microsoft, Apache-2.0', expected: {
      phase: oracle.endsWith('.js') ? 'emit' : 'diagnostics', oracle,
    },
  });
}

function division(test, checkLines, selection) {
  return record('Test262', 'test/language/expressions/division/S11.5.2_A4_T' + test + '.js',
    script, harness, {
      clause: '11.5.2_A4_T' + test, selection, checkLines,
      notice: 'Sputnik authors, 2009, BSD', expected: { phase: 'runtime', result: 'normal' },
      environment: 'ECMA-262-2025', options: 'default',
    });
}

export const cases = freeze([
  compiler('preserveConstEnums', 'preserveConstEnums=true', 'preserveConstEnums.js',
    'Keep both runtime writes to the same reverse key'),
  compiler('constEnumErrors', 'lib=es5', 'constEnumErrors.errors.txt',
    'Full diagnostics including TS2651 and TS2476'),
  compiler('constEnums', 'default', 'constEnums.js', 'Merged declarations and computed members'),
  division(4, [12, 17, 22, 27], 'Infinite operands and NaN'),
  division(8, [14, 23, 32, 41, 50, 59], 'Signed zero with reciprocal checks'),
  division(9, [14, 19, 24, 29, 34], 'Overflow including nested division in check 5'),
  division(10, [16, 21, 30, 35, 44, 49, 54, 59], 'Underflow and subnormal rounding'),
  record('Test262', 'harness/byteConversionValues.js', [], [], {
    kind: 'data', clause: 'SU-06', notice: v8, selection: 'Signed and unsigned 32-bit conversions',
    expected: { phase: 'extraction', rows: 56, firstLine: { values: 14, Int32: 364, Uint32: 422 } },
    deferred: { index: 20, reason: 'undefined requires coercion' },
  }),
  record('Test262', 'test/language/module-code/instn-iee-err-circular.js', ['module'],
    [...harness, 'test/language/module-code/instn-iee-err-circular_FIXTURE.js'], {
      clause: 'sec-moduledeclarationinstantiation', notice: v8,
      selection: 'Reject a circular indirect export before evaluation',
      expected: { phase: 'resolution', error: 'SyntaxError', evaluated: false },
      environment: 'ECMA-262-2025', options: 'module',
    }),
  record('Test262', 'test/built-ins/Promise/resolve/resolve-thenable.js', script,
    [...harness, 'harness/doneprintHandle.js'], {
      clause: '25.4.4.5', notice: v8, selection: 'Thenable identity and explicit completion',
      expected: { phase: 'runtime', result: '$DONE' },
      environment: 'ECMA-262-2025', options: 'async',
    }),
  record('Node', 'test/parallel/test-path-join.js', ['commonjs'], ['test/common/index.js'], {
    clause: 'SU-08', notice: 'Node.js and component notices', environment: 'Node-22.13.0',
    options: 'parallel', selection: 'POSIX and Windows join tables in one host case',
    expected: { phase: 'host', exit: 0 },
  }),
]);

const divisionChecks = cases.reduce((n, c) => n + (c.checkLines?.length ?? 0), 0);
const conversionChecks = (cases.find(c => c.kind === 'data').expected.rows - 1) * 2;
const plannedVectors = divisionChecks + conversionChecks;
export const paths = freeze([
  { id: 'upstream', compare: 'Unmodified case and pinned harness against upstream oracle' },
  { id: 'direct-lean', compare: 'Lean primitive against independent expected words', plannedVectors },
  { id: 'generated-lean', compare: 'Generated Lean against independent expected words', plannedVectors },
  { id: 'project', compare: 'Actual project emit on the reference host against generated Lean', plannedVectors },
].map(path => ({ ...path, executed: 0 })));

// Self-test the accounting rule independently of runner availability.
export function account(variants, outcomes) {
  const pending = new Map(variants.map(v => [v.id, v.originalId]));
  if (pending.size !== variants.length) throw new Error('duplicate variant');
  const files = new Set(pending.values());
  const incomplete = new Set();
  let passed = 0;
  for (const { id, status } of outcomes) {
    if (!pending.has(id)) throw new Error('unknown or duplicate outcome');
    if (status === 'pass') passed++;
    else if (['mismatch', 'unsupported', 'harness-failure', 'reference-failure',
      'exhausted', 'quarantined', 'skipped'].includes(status)) incomplete.add(pending.get(id));
    else throw new Error('unknown status');
    pending.delete(id);
  }
  for (const file of pending.values()) incomplete.add(file);
  return {
    files: files.size, completeFiles: files.size - incomplete.size,
    applicable: variants.length, missing: pending.size, passed,
    complete: passed > 0 && passed === variants.length,
  };
}

const selection = { adapter, profile, cases, paths };
export const inventory = freeze({
  ...selection,
  digest: createHash('sha256').update(JSON.stringify(selection)).digest('hex'),
  status: 'blocked',
  reason: 'Inventory only. Fixture closure, execution approval and OS-isolated runners pending.',
  upstream: account(cases.flatMap(c => c.variants), []),
});

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  console.log(JSON.stringify(inventory, null, 2));
}
