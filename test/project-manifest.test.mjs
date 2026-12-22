// Trusted local example only. Never evaluate a source or manifest selected by a caller.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { test } from 'node:test';
import { fileURLToPath } from 'node:url';
import { cli, verify } from './support.mjs';
import { hash } from './project/harness.mjs';
import { replayExample } from './project/manifest.mjs';

const plan = fileURLToPath(new URL('../examples/project/project.json', import.meta.url));
const targets = ['javaScript', 'heap'];
const samples = new Map();
let replay;
function sample(target) {
  if (!samples.has(target)) {
    const args = ['--project', 'translate', plan];
    if (target === 'heap') args.push('--heap');
    const run = spawnSync(cli, args, { timeout: 60_000, windowsHide: true });
    assert.ifError(run.error);
    assert.equal(run.status, 0, run.stderr.toString());
    assert.equal(run.stderr.length, 0);
    replay ??= replayExample(cli);
    const code = replay(run.stdout, target);
    samples.set(target, { bytes: run.stdout, code });
  }
  return samples.get(target);
}

test('reconstruct the project manifests from stock compiler writes and trusted sources', () => {
  for (const target of targets) sample(target);
});

test('fresh internal hashes cannot justify changing independent manifest inputs', () => {
  const { bytes } = sample('javaScript');
  const invalid = (data, target = 'javaScript') =>
    assert.throws(() => replay(data, target), { name: 'AssertionError' });
  invalid(Buffer.concat([bytes, Buffer.from('\n')]));
  invalid(Buffer.from(bytes.toString().replace('{', '{"major":"1",')));
  invalid(bytes, 'heap');
  const seal = frame => {
    const raw = Buffer.from(JSON.stringify(frame.payload));
    frame.digest = hash(raw);
    frame.length = String(raw.length);
  };
  for (const edit of [
    m => { m.major = '2'; },
    m => { m.producer = 'f'.repeat(64); },
    m => m.dependencies.reverse(),
    m => { m.payload.materials.writes[0].digest = '0'.repeat(64); },
    m => { m.payload.materials.probes.length = 0; },
    m => { m.payload.materials.compilerEdges[0].to = 'other.ts'; },
    m => { m.payload.origins[0].helpers.push('unsupported'); },
    m => { m.payload.loadPlan.payload.requests[0].start = '0'; },
    m => { m.payload.loadPlan.payload.modules.pop(); },
    m => { m.payload.loadPlan.request = 'b'.repeat(64); },
    m => { m.payload.loadPlan.dependencies[2] = m.payload.parser.acorn = 'a'.repeat(64); },
    m => { m.payload.lean.imports.shift(); },
    m => { m.payload.lean.code += '-- changed\n'; },
    m => { m.payload.evidence.certification = 'passed'; },
  ]) {
    const m = JSON.parse(bytes);
    edit(m);
    const { loadPlan, lean } = m.payload;
    seal(loadPlan);
    m.dependencies[3] = loadPlan.digest;
    m.dependencies[4] = lean.digest = hash(lean.code);
    seal(m);
    invalid(Buffer.from(JSON.stringify(m)));
  }
});

for (const target of targets) {
  test('replay the checked ' + target + ' project on both sides of zero in Lean', t => {
    const { code } = sample(target);
    const result = target === 'heap'
      ? 'let .returned (.prim (.number x)) := Heap.observe 500 (Generated.remaining args) | none'
      : `let initial ← Local.start (Generated.remaining args)
  let ([.returned (.number x)], .done) := Local.machine.run 100 initial | none`;
    const inputs = [[2.5, 500], [1, 1500], [-0, 0], [-0, -0]];
    const bits = n => {
      const word = Buffer.alloc(8);
      word.writeDoubleBE(n);
      return '0x' + word.toString('hex');
    };
    const checks = inputs.map(args => '#eval IO.println (remainingBits [' +
      args.map(n => '.number (.ofBits ' + bits(n) + ')').join(', ') + ']).get!').join('\n');
    const log = verify(t, code + `
open Leaner.Source
def remainingBits (args : List Value) : Option Nat := do
  ${result}
  return x.toBits
${checks}
`);
    if (log !== null) {
      assert.deepEqual(log.trim().split(/\r?\n/),
        inputs.map(([km, distance]) => String(BigInt(bits(km * 1000 - distance)))));
    }
  });
}
