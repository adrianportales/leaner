import assert from 'node:assert/strict';
import test from 'node:test';
import { compile, executeInlinedFixture, translate, verify } from './support.mjs';

test('enum reads use the same finite binary64 constants as tsc inlining', async t => {
  const source = `
    export const enum Flags {
      None, First, Next = First << 30, Opposite = -(1 << 30),
      MaxByte = 255, MaxWord = 0xffff_ffff, Third = 1 / 3, Zero = -0
    }
    const enum More { ByteCount = Flags.MaxByte + 1 }
    export function values(): number[] {
      return [Flags.None, Flags.First, Flags.Next, Flags.Opposite,
              Flags.MaxByte, Flags.MaxWord, Flags.Third, Flags.Zero, More.ByteCount];
    }
    export function bound(value: number): number {
      return value > Flags.MaxByte ? Flags.MaxByte : value | 0;
    }
  `;
  const reference = await executeInlinedFixture(source);
  const constants = reference.values();
  assert.deepEqual(constants, [0, 1, 1073741824, -1073741824, 255, 4294967295, 1/3, 0, 256]);
  const words = constants.map(n => {
    const bits = new DataView(new ArrayBuffer(8));
    bits.setFloat64(0, n);
    return bits.getBigUint64(0);
  });
  const code = translate(source);
  assert.doesNotMatch(code, /Flags|More/);
  verify(t, code + `
example : Generated.values.map JS.Number.toBits = [${words}] := by decide
example : Generated.bound (JS.Number.ofInt 256) = JS.Number.ofInt ${reference.bound(256)} := by decide
example : Generated.bound (JS.Number.ofInt 1) = JS.Number.ofInt ${reference.bound(1)} := by decide
`);
});

test('a local field with the same spelling remains a projection', t => {
  const code = translate(`
    const enum Limits { Limit = 17 }
    interface Config { Limit: number }
    function get(Limits: Config) { return Limits.Limit; }
    const fromField = get({ Limit: 3 });
    const fromEnum = Limits.Limit;
  `);
  verify(t, code + `
example : Generated.fromField = JS.Number.ofInt 3 := by decide
example : Generated.fromEnum = JS.Number.ofInt 17 := by decide
`);
});

test('const enums require the binary64 mode even when the declarations are unused', () => {
  const source = 'const enum Limits { Max = 255 }';
  for (const numbers of ['int', 'reject']) assert.equal(compile(source, { numbers }).ok, false);
  assert.doesNotMatch(translate(source), /import Leaner|Limits/);
});

test('unmodeled enum forms fail closed even when tsc would permit them', () => {
  for (const source of [
    'enum E { A = 2 }',
    'declare const enum E { A = 2 }',
    'namespace N { export const enum E { A = 2 } }',
    'const enum E { A = 1 } const enum E { B = 2 }',
    'const enum E { A = "a" }',
    'const enum E { A = 2, B = "b" } const n = E.A;',
    'const enum E { A = 1 / 0 }',
    'const enum E { A = 0 / 0 }',
    'const enum E { A = (1 as any) }',
    'const enum E { A = get() } function get() { return 4; }',
    'const enum E { A = 1 } const n = E["A"];',
    'const enum E { A = 1 } const n = E?.A;',
    'const enum E { A = 1 } function get(n: E) { return n; }',
    'const enum E { A = 1 } const n = E.A as number;',
    'const enum E { [("key")] = 2 }',
    'const enum E { __proto__ = 1 }',
  ]) {
    const result = compile(source);
    assert.equal(result.ok, false, source);
    assert.ok(result.diagnostics[0].line >= 1);
  }
});
