// Build imports once before the parallel Node tests run Lean on the trusted fixtures.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { dirname, join } from 'node:path';

const lean = process.env.LEAN || 'lean';
const options = { cwd: new URL('../', import.meta.url), timeout: 30_000, windowsHide: true };
const probe = spawnSync(lean, ['--version'], { ...options, encoding: 'utf8' });
if (probe.error?.code === 'ENOENT' && process.env.LEANER_REQUIRE_LEAN !== '1') {
  process.exit(0);
}
assert.ifError(probe.error);
assert.equal(probe.status, 0, probe.stdout + probe.stderr);

const lake = join(dirname(lean), 'lake');
const build = spawnSync(lake, [
  'build', 'Leaner.Runtime.Number', 'Leaner.Source', 'Leaner.Source.BigInt.Controls',
  'Leaner.Check.Erasure',
  'Leaner.Source.Local.Certified', 'Leaner.Source.Local.Formula', 'Leaner.Source.Local.Infix',
  'Leaner.Source.Local.Predicate', 'Leaner.Source.Local.Named', 'Leaner.Source.Local.Control',
  'Leaner.Source.Local.Calls', 'Leaner.Source.Local.Switch', 'Leaner.Source.Local.Labels',
  'Leaner.Source.Local.BooleanExpr', 'Leaner.Source.Local.Binding',
  'Leaner.Source.Local.Equality', 'Leaner.Source.Local.Unary', 'Leaner.Source.Local.Branch',
  'Leaner.Source.Local.Compose', 'Leaner.Source.Local.Arithmetic', 'Leaner.Source.Local.While',
  'Leaner.Source.Local.Conditional', 'Leaner.Source.Local.Fold', 'Leaner.Source.Local.MappedUnary',
], { ...options, timeout: 360_000, stdio: 'inherit' });
assert.ifError(build.error);
assert.equal(build.status, 0, 'Lake failed to build the Leaner runtime');

// Heap verification has a separate import graph and cold build budget.
const heap = spawnSync(lake, ['build', 'Leaner.Source.Heap', 'Leaner.Source.Heap.Certified'], {
  ...options, timeout: 600_000, stdio: 'inherit',
});
assert.ifError(heap.error);
assert.equal(heap.status, 0, 'Lake failed to build the ECMAScript heap runtime');
