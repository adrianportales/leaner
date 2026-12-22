// Run only with the local executables built by elf.sh. The project, tools
// and every executable path come from this checkout and its private trials.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { hash } from '../../project/harness.mjs';
import { replayExample } from '../../project/manifest.mjs';

const root = fileURLToPath(new URL('../../../', import.meta.url));
const trial = join(root, 'trial');
const out = mkdtempSync(join(trial, 'published-'));
const plan = join(root, 'examples/project/project.json');
const env = {
  ...process.env,
  LEANER_TYPESCRIPT: join(root, 'node_modules/typescript'),
  LEANER_ACORN: join(root, 'node_modules/acorn'),
};
const publications = new Map();
const programs = new Map();
let common;

function invoke(cli, target, operation, digest, status = 0) {
  const args = ['--json', '--project', operation, plan, '-o', out];
  if (target === 'heap') args.push('--heap');
  if (digest) args.push('--expect', digest);
  const child = spawnSync(cli, args, { cwd: trial, env, encoding: 'utf8', timeout: 60_000 });
  assert.ifError(child.error);
  assert.equal(child.status, status, child.stderr || child.stdout);
  assert.equal(status ? child.stdout : child.stderr, '');
  return JSON.parse(child.stderr || child.stdout);
}

function publish(cli, target, validate) {
  const receipt = invoke(cli, target, 'translate');
  const { digest } = receipt;
  assert.equal(receipt.status, 'published');
  assert.match(digest, /^[a-f0-9]{64}$/);
  const file = digest + '.json';
  const bytes = readFileSync(join(out, file));
  assert.equal(hash(bytes), digest);
  assert.ok(!publications.has(file), 'distinct producers and targets need distinct generations');
  publications.set(file, bytes);
  validate(bytes, target);

  const { payload } = JSON.parse(bytes);
  const { materials, origins, parser, loadPlan, lean } = payload;
  const { snapshot, compilerRequest, ...inputs } = materials;
  const observation = { inputs, origins, parser, graph: loadPlan.payload, digest: loadPlan.digest };
  common ??= observation;
  assert.deepEqual(observation, common);
  if (!programs.has(target)) programs.set(target, lean);
  assert.deepEqual(lean, programs.get(target));
  return { digest, snapshot, compilerRequest };
}

for (const profile of ['debug', 'release']) {
  const binary = name => join(trial, name, profile);
  const original = replayExample(binary('aa'));
  const relocated = replayExample(binary('ba'));
  for (const target of ['javaScript', 'heap']) {
    const a = publish(binary('aa'), target, original);
    const b = publish(binary('ba'), target, relocated);
    assert.notEqual(a.snapshot, b.snapshot);
    assert.notEqual(a.compilerRequest, b.compilerRequest);
    for (const name of ['aa', 'aa2', 'ab', 'ba']) {
      const { digest } = name === 'ba' ? b : a;
      assert.deepEqual(invoke(binary(name), target, 'freshness', digest),
        { schema: 'ProjectReceipt/1.0', digest, status: 'fresh' });
    }
    for (const [name, other] of [['aa', b], ['ba', a]]) {
      const errors = invoke(binary(name), target, 'freshness', other.digest, 1);
      assert.equal(errors[0].code, 'CLI_STALE');
    }
    console.log(profile, target, 'generations', a.digest, b.digest);
  }
}
assert.deepEqual(readdirSync(out).sort(), [...publications.keys()].sort());
for (const [file, bytes] of publications) assert.deepEqual(readFileSync(join(out, file)), bytes);
console.log('Load plan', common.digest);
for (const [target, lean] of programs) console.log(target, 'Lean', lean.digest);
