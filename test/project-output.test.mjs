import assert from 'node:assert/strict';
import test from 'node:test';
import ts from 'typescript';
import { captureWrites, decideAdmission } from '../src/project/outputs.mjs';

// A deliberately incomplete compiler double. A successful status alone
// must never be sufficient to admit a JS file tree.
const file = ts.createSourceFile('/project/in.ts', 'export const n = 1;', ts.ScriptTarget.ES2022, true);
const payload = { files: [{ path: 'in.ts' }], aliases: [] };
function run(paths, inventory = payload) {
  return captureWrites(ts, {
    getSourceFiles: () => [file],
    getSourceFile: () => file,
    getCompilerOptions: () => ({ declaration: true, sourceMap: true, declarationMap: true }),
    emit(_, write) {
      for (const path of paths) write(path, file.text, false, undefined, [file]);
      return { emitSkipped: false, diagnostics: [] };
    },
  }, inventory);
}

test('project capture refuses duplicate writes, unrelated destinations and input collisions', () => {
  const output = '/project/dist/in.js';
  assert.throws(() => run([output, output]), /duplicate/i);
  for (const bad of ['/tmp/in.js', '/project/dist/../in.ts', '/project/dist/other.js']) {
    assert.throws(() => run([bad]), /output/i);
  }
  for (const path of ['dist/in.js', 'DIST/in.JS', 'dist/in.js/index.ts', 'dist']) {
    assert.throws(() => run([output], { ...payload, files: [...payload.files, { path }] }), /path|directory/i);
  }
});

test('missing executable and partial writes remain visible even after reported success', () => {
  const clean = { diagnostics: [], gaps: [] };
  const empty = run([]);
  assert.equal(empty.missing.length, 4);
  assert.deepEqual(decideAdmission(empty, clean), ['incomplete', 'no-executable']);
  const partial = run(['/project/dist/in.js']);
  assert.equal(partial.missing.length, 3);
  assert.deepEqual(decideAdmission(partial, clean), ['incomplete']);
});
