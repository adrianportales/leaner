import assert from 'node:assert/strict';
import test from 'node:test';
import { shareFunctions } from './test262/heap/batch.mjs';
import { observer } from './test262/heap/replay.mjs';
import { modes, prepareVariant, scriptMain } from './test262/heap/script.mjs';

test('script replay expands ordinary files and respects Test262 mode flags', () => {
  assert.deepEqual(modes({ flags: [] }), ['strict', 'sloppy']);
  assert.deepEqual(modes({ flags: ['generated'] }), ['strict', 'sloppy']);
  assert.deepEqual(modes({ flags: ['generated', 'onlyStrict'] }), ['strict']);
  assert.deepEqual(modes({ flags: ['module'] }), ['module']);
});

test('script replay distinguishes source modes and keeps complete input bytes', () => {
  const testBody = 'test();\r\n// tail';
  const cache = new Map([['file', Buffer.from(testBody)]]);
  const row = { path: 'file', includes: ['one', 'two'] };
  const strict = '"use strict";\n';
  for (const name of ['assert.js', 'sta.js', 'one', 'two']) cache.set('harness/' + name, Buffer.from(name));
  const full = 'assert.js\n;\nsta.js\n;\none\n;\ntwo\n;\n' + testBody + '\n;\n';
  const check = (mode, source) => assert.deepEqual(prepareVariant(cache, row, mode), {
    input: Buffer.from(source), script: mode !== 'module',
  });
  check('strict', strict + full + 'true;\n');
  check('sloppy', full + 'true;\n');
  check('module', full + 'export const __leanerTest262Completed = true;\n');
  row.negative = { phase: 'parse', type: 'SyntaxError' };
  check('strict', strict + testBody);
  check('sloppy', testBody);
  check('module', testBody);
});

test('the observer reads statement completion for scripts and an export for modules', () => {
  assert.match(observer('3 ', true), /let start := Generated\.ts_init\n/);
  assert.doesNotMatch(observer('3 ', true), /readExport/);
  assert.match(observer('3 ', true), /IO.println \("3 test262 "/);
  assert.match(observer(), /let start := readExport Generated\.ts_program "__leanerTest262Completed"\n/);
});

test('a one-sample host clock is opt-in and leaves the entry path intact', () => {
  for (const script of [true, false]) {
    const plain = observer('2 ', script);
    const supplied = observer('2 ', script, true);
    assert.doesNotMatch(plain, /host\.clock/);
    assert.ok(supplied.includes(plain.match(/let start := .*/)[0]));
    assert.match(supplied, /world\.host\.clock := \[0\]/);
  }
});

test('the clock is recorded on blocked runs and rejected for the original replay', t => {
  const log = t.mock.method(console, 'log', () => {});
  const err = t.mock.method(console, 'error', () => {});
  assert.equal(scriptMain(['--epoch-clock', '']), 1);
  const result = JSON.parse(log.mock.calls[0].arguments[0]);
  assert.equal(result.status, 'blocked');
  assert.equal(result.executed, 0);
  assert.deepEqual(result.host, { clock: [0] });
  assert.equal(scriptMain(['--epoch-clock', '', 'original']), 2);
  assert.match(err.mock.calls[0].arguments[0], /Usage/);
});

test('batch sharing requires identical closed bytecode and is local to one batch', () => {
  const header = 'private def ts_function1 : _root_.Leaner.Source.Heap.Function :=';
  const original = header + '\n  { name := "helper", form := .ordinary, arity := 0, ' +
    'selfName := none, source := some (0, 4, 12), body := #[\n    .lit .undefined,\n    .ret] }';
  const seen = new Map();
  const untouched = text => ({ program: text, shared: 0 });
  assert.deepEqual(shareFunctions(original, 0, seen), untouched(original));
  assert.deepEqual(shareFunctions(original, 1, new Map()), untouched(original));
  for (const changed of [
    original.replace('0, 4, 12', '0, 5, 12'),
    original.replace('.lit .undefined', '.lit .null'),
    original.replace('source :=', 'strict := false, source :='),
    original.replace('.lit .undefined', '.closure 2'),
  ]) assert.deepEqual(shareFunctions(changed, 1, seen), untouched(changed));
  const renumbered = original.replace('ts_function1', 'ts_function2');
  assert.deepEqual(shareFunctions(renumbered, 2, seen), {
    shared: 1,
    program: header.replace('ts_function1', 'ts_function2') + '\n  _root_.Replay0.Generated.ts_function1',
  });
  const entry = original.replace('ts_function1', 'ts_function0');
  const other = original.replace('private def', 'def');
  const program = [entry, original, other].join('\n\n');
  for (const index of [2, 3]) {
    assert.deepEqual(shareFunctions(program, index, seen), {
      shared: 1,
      program: [entry, header + '\n  _root_.Replay0.Generated.ts_function1', other].join('\n\n'),
    });
  }
});
