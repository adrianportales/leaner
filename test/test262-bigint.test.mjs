import assert from 'node:assert/strict';
import test from 'node:test';
import { integer, leanBatches, verifyInGroups } from './test262/bigint.mjs';

function literal(token) {
  if (token.endsWith('n') || token === '(-1n)') return `(.lit (.bigint (${integer(token)})))`;
  const magnitude = token.replace(/^-/, '');
  const n = magnitude.startsWith('Number.') ? Number[magnitude.slice(7)] : Number(magnitude);
  assert.equal(Number.isNaN(n), magnitude === 'NaN');
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(token.startsWith('-') ? -n : n);
  return `(.lit (.number (.ofBits 0x${bits.toString('hex')})))`;
}

function machineExpr({ left, op, right }) {
  if (op === '**') return `(.powBigInt ${literal(left)} (${integer(right)}))`;
  // Reversing the comparison is safe here because both operands are literals.
  const [a, b] = op.startsWith('>') ? [right, left] : [left, right];
  const name = { '+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'rem',
    '<': 'lt', '>': 'lt', '<=': 'le', '>=': 'le' }[op];
  return `(.bin .${name} ${literal(a)} ${literal(b)})`;
}

test('Test262 BigInt arithmetic and Number comparisons on Lean machine', t => {
  verifyInGroups(t, (batch, offset) => 'import Lemma.Source.Local\n' +
    leanBatches(batch, row => 'execute ' + machineExpr(row), offset));
});
