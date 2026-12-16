// Run after Lake builds the actual generated modules and their proofs.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';

const proofs = [
  'Quota.allocate_bounds',
  'Numbers.difference_safe', 'Numbers.difference_at_max_safe',
  'Numbers.selfEqual_iff', 'Numbers.sameZero_iff',
  'VSCode.toUint8_spec', 'VSCode.toUint8_range', 'VSCode.toUint8_fixed', 'VSCode.toUint8_idempotent',
  'VSCode.toUint32_negative_iff', 'VSCode.toUint32_upper_half', 'VSCode.toUint32_not_idempotent',
  ...['ofBits_toBits', 'roundEven_nearest', 'roundEven_tie', 'topBit_eq_log2',
    'ofInt_encoding', 'truncInt_ofInt', 'add_comm', 'sub_self', 'add_exact',
    'sub_exact', 'mul_exact', 'toInt32_bounds', 'toUint32_lt'].map(p => 'JS.Number.' + p),
];

const audit = spawnSync('lake', ['env', 'lean', '--stdin'], {
  input: [
    'import Proofs', 'import NumberProofs', 'import VSCodeProofs',
    'open JS.Number',
    'example (x : Int) (hx : Safe x) (hs : Safe (x + 2)) :',
    '    Numbers.difference (ofInt x) = ofInt 2 := Numbers.difference_safe x hx hs',
    'example : Numbers.difference (ofInt 9007199254740991) = ofInt 1 := Numbers.difference_at_max_safe',
    'example (x : JS.Number) : ∃ n : Int, 0 ≤ n ∧ n ≤ 255 ∧ VSCode.toUint8 x = ofInt n :=',
    '  VSCode.toUint8_range x',
    'example (x : JS.Number) : VSCode.toUint8 (VSCode.toUint8 x) = VSCode.toUint8 x :=',
    '  VSCode.toUint8_idempotent x',
    'example (x : JS.Number) : lt (VSCode.toUint32 x) zero = true ↔',
    '    le (ofInt 2147483648) x = true ∧ le x (ofInt 4294967295) = true :=',
    '  VSCode.toUint32_negative_iff x',
    'example (n : Int) (lo : 2147483648 ≤ n) (hi : n ≤ 4294967295) :',
    '    VSCode.toUint32 (ofInt n) = ofInt (n - 4294967296) := VSCode.toUint32_upper_half n lo hi',
    ...proofs.map(name => '#print axioms ' + name), '',
  ].join('\n'),
  encoding: 'utf8', timeout: 60_000, windowsHide: true,
});
assert.ifError(audit.error);
assert.equal(audit.status, 0, audit.stdout + audit.stderr);
const allowed = new Set(['propext', 'Classical.choice', 'Quot.sound']);
for (const name of proofs) {
  const line = audit.stdout.split(/\r?\n/).find(s => s.startsWith(`'${name}' `));
  assert.ok(line, 'No axiom report for ' + name);
  if (line.endsWith('does not depend on any axioms')) continue;
  const list = /depends on axioms: \[([^\]]+)\]/.exec(line);
  assert.ok(list, line);
  for (const axiom of list[1].split(', ')) assert.ok(allowed.has(axiom), line);
}
console.log(`Checked the dependencies of ${proofs.length} Lean theorems.`);
