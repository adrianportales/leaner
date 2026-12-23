import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const example = name => join(root, 'examples/runtime', name);
const lean = process.env.LEAN || 'lean';
const hash = bytes => createHash('sha256').update(bytes).digest('hex');

test('generate and independently replay the exact hello.js claim', t => {
  const dir = mkdtempSync(join(tmpdir(), 'lemma-proof-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const env = { ...process.env, LEAN_PATH: [dir, join(root, '.lake/build/lib/lean')].join(delimiter) };
  function check(args, status = 0) {
    const p = spawnSync(lean, args, { cwd: root, env, timeout: 60_000, encoding: 'utf8', windowsHide: true });
    assert.ifError(p.error);
    assert.equal(p.status, status, p.stdout + p.stderr);
    if (status === 0) assert.doesNotMatch(p.stdout + p.stderr, /sorryAx|declaration uses 'sorry'/);
    return p.stdout + p.stderr;
  }

  const source = readFileSync(example('hello.js'));
  const expected = readFileSync(example('hello.expected'));
  assert.equal(hash(source), '530a75b601d8bd3924f7f1122d7b94950d35c70a4f1f2cb7050aabc01c0220f7');
  assert.deepEqual(expected, Buffer.from('7\n'));
  function generate(bytes, event, status = 0) {
    const script = join(dir, 'input.js'), trace = join(dir, 'expected');
    writeFileSync(script, bytes);
    writeFileSync(trace, event);
    return check(['--run', 'test/runtime/Generate.lean', script, trace], status);
  }
  function build(text, status = 0) {
    const path = join(dir, 'HelloProof.lean');
    writeFileSync(path, text);
    return check(['-R', dir, '-o', join(dir, 'HelloProof.olean'), path], status);
  }
  const review = (status = 0) => check(['test/runtime/Review.lean'], status);
  const generated = generate(source, expected);
  assert.equal(generated, readFileSync(example('HelloProof.lean'), 'utf8'), 'stale checked-in declaration');
  build(generated);
  const log = review();
  assert.match(log, /Checked HelloProof\.result/);
  assert.match(log, /Checked Lemma\.Script\.Executes\.exact_trace/);
  assert.match(log, /Checked Lemma\.Script\.executes_iff/);
  assert.match(log, /Checked Lemma\.Script\.Expr\.steps_eq/);
  assert.match(log, /Checked Lemma\.Script\.enough_steps/);
  assert.match(log, /Checked Lemma\.Script\.insufficient_steps/);
  assert.match(log, /Checked Lemma\.Script\.normal_iff/);
  assert.match(log, /Checked Lemma\.Script\.parsed_trace/);
  assert.match(log, /Checked Lemma\.Script\.parsed_steps/);
  assert.match(log, /Checked Lemma\.Script\.default_run/);
  assert.match(log, /Checked Lemma\.Script\.arithmetic_file/);
  assert.match(log, /Checked Lemma\.Script\.Functions\.flip_twice/);
  assert.match(log, /Checked Lemma\.Script\.Functions\.run_choose/);
  assert.match(log, /Checked Lemma\.Script\.Functions\.run_fallthrough/);
  assert.match(log, /Checked Lemma\.Script\.Functions\.step_temporal_dead_zone/);
  t.diagnostic('Declaration SHA-256 ' + hash(generated));
  for (const line of log.trim().split(/\r?\n/)) t.diagnostic(line);

  const changed = source.toString().replace('3', '4');
  assert.notEqual(changed, source.toString());
  assert.match(build(generate(changed, expected), 1), /decide/);
  assert.match(build(generate(source, '8\n'), 1), /decide/);
  assert.match(generate(source, '7\n8\n', 1), /one safe integer/);
  assert.match(generate(source, '9007199254740992\n', 1), /one safe integer/);
  assert.match(generate(Buffer.alloc(4097, 32), expected, 1), /source limit/);

  // These replacements compile on their own. Only the independently
  // authored review checks that the required statement is still present.
  const spaced = source.toString().replace(' + ', '  + ');
  const other = generate(spaced, expected);
  assert.notEqual(other, generated);
  build(other);
  assert.match(review(1), /Unexpected statement/);
  build(generate(Buffer.concat([source, Buffer.from('\n')]), expected));
  assert.match(review(1), /Unexpected statement/);
  build(generate(changed, '9\n'));
  assert.match(review(1), /Unexpected statement/);
  build(generated.replace('fuel := defaultFuel', 'fuel := 11'));
  assert.match(review(1), /Unexpected proof/);
  // Even an unchanged subject, proof head and budget can hide a new axiom.
  const assumed = generated
    .replace('theorem HelloProof.result', 'axiom unchecked : False\n\ntheorem HelloProof.result')
    .replace('(by decide +kernel)', '(False.elim unchecked)');
  build(assumed);
  assert.match(review(1), /Unexpected axioms for HelloProof\.result/);
  build('import Lemma.Script.Proofs\n');
  assert.match(review(1), /Missing theorem HelloProof.result/);
  build('import Lemma.Script.Proofs\ntheorem HelloProof.result : True := trivial\n');
  assert.match(review(1), /Unexpected statement/);
});
