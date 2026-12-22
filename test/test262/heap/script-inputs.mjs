// Assemble the same input bytes for execution and offline report review.
// Review reads only the pinned inputs and never invokes the compiler.
import { controls } from './replay.mjs';
import { assemble, startup } from './selection.mjs';

const directive = Buffer.from('"use strict";\n');
export const counts = () => ({ passed: 0, failed: 0, unsupported: 0, blocked: 0, exhausted: 0, skipped: 0 });

export function modes(row) {
  if (row.flags.includes('module')) return ['module'];
  if (row.flags.includes('onlyStrict')) return ['strict'];
  return ['strict', 'sloppy'];
}

function prefix(source, variant) {
  return variant === 'strict' ? Buffer.concat([directive, source]) : source;
}

function runtimeInput(files, body, variant, includes = []) {
  const script = variant !== 'module';
  const parts = [...startup, ...includes.map(name => 'harness/' + name)].map(path => files.get(path));
  const input = prefix(assemble([...parts, body], script), variant);
  return { input, script };
}

export function prepareVariant(files, row, variant) {
  const raw = files.get(row.path);
  if (row.negative) return { input: prefix(raw, variant), script: variant !== 'module' };
  return runtimeInput(files, raw, variant, row.includes);
}

// Test both directions of a goal-sensitive distinction before crediting
// any negative case. Await can name a binding in strict Script code.
function syntaxInputs(variant) {
  const script = variant !== 'module';
  const good = { sloppy: 'with ({}) {}', strict: 'var await;', module: 'export const x = 1;' };
  const bad = { sloppy: 'let x; let x;', strict: 'with ({}) {}', module: 'var await;' };
  return [
    { name: 'valid syntax', input: prefix(Buffer.from(good[variant]), variant), script },
    { name: 'early error', input: prefix(Buffer.from(bad[variant]), variant), script },
  ];
}

export function controlInputs(files, phase, variant, epochClock) {
  if (phase === 'syntax') return syntaxInputs(variant);
  const clock = epochClock ? 'assert.sameValue(Date.now(), 0);\n' : '';
  const scope = variant === 'module' ? 'assert.sameValue(this, undefined);' : `
    function checkReceiver() { return this; }
    assert.sameValue(this, globalThis);
    assert.sameValue(globalThis.checkReceiver, checkReceiver);
    assert.sameValue(checkReceiver(), ${variant === 'strict' ? 'undefined' : 'globalThis'});
  `;
  return controls.map(([name, body, expected]) => ({
    name,
    ...runtimeInput(files, Buffer.from(clock + scope + '\n' + body), variant), expected,
  }));
}
