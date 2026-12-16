import { readFileSync } from 'node:fs';
import test from 'node:test';
import { executeFixture, translate, verify } from './support.mjs';

test('quota allocation preserves the running balance across enabled and disabled requests', async t => {
  // Execute only the repository's trusted example, using the same source for both compilers.
  const source = readFileSync(new URL('../examples/Quota.ts', import.meta.url), 'utf8');
  const code = translate(source, { namespace: 'Quota' });
  const { allocate } = await executeFixture(source);

  const large = 2n ** 80n + 1n;
  const request = (amount, enabled = true) => ({ amount, enabled });
  const batches = [
    [],
    [request(1n)],
    [request(large, false)],
    [request(-large), request(0n)],
    [request(2n), request(3n)],
    [request(1n), request(large, false), request(-3n), request(2n)],
    [request(large - 1n), request(3n), request(1n)],
    [request(large), request(large), request(large)],
  ];
  const examples = [];
  for (const available of [-large, 0n, 1n, 5n, large, 2n * large + 1n]) {
    for (const batch of batches) {
      const expected = allocate(available, batch);
      const items = batch.map(({ amount, enabled }) => `{ amount := ${amount}, enabled := ${enabled} }`);
      const actual = `Quota.allocate (${available}) [${items.join(', ')}]`;
      examples.push(`example : ${actual} = ${expected} := by decide`);
    }
  }

  await t.test(`Lean agrees with Node on ${examples.length} allocations`, t => {
    verify(t, code + '\n' + examples.join('\n') + '\n');
  });
});
