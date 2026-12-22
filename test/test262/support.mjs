import { createHash } from 'node:crypto';
import { spawnSync } from 'node:child_process';

export function sha256(bytes) {
  return createHash('sha256').update(bytes).digest('hex');
}

// The caller supplies Lean terms constructed from digest-checked fixture tables.
export function verify(source) {
  const run = spawnSync('lake', ['env', 'lean', '--stdin'], {
    input: source, encoding: 'utf8', timeout: 240000,
  });
  if (run.error) throw run.error;
  if (run.status !== 0) throw new Error(run.stderr + run.stdout);
  return run.stdout;
}
