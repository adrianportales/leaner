// On demand after npm ci, cargo build --locked and lake build Leaner.Source.Local.
// node test/javascript/regexp.mjs
// Compare fresh literals only. The reference expressions and text corpus are
// local, deterministic and bounded. The differential run sends only programs
// and inputs to Lean. The separate kernel checks use the standard as oracle.
import assert from 'node:assert/strict';
import { sha256 } from '../baseline/observe.mjs';
import { translateJavaScript, verify } from '../support.mjs';

assert.equal(process.versions.unicode, '16.0', 'use a Node binary with Unicode 16.0');
const inputs = [
  '', 'k', 'K', 'K', 's', 'S', 'ſ', 'ς', 'Σ', 'σ', 'ß', 'ẞ', 'SS', 'ss', 'I', 'ı', 'i', 'İ',
  'æ', 'Æ', 'µ', 'μ', 'Μ', 'é', 'e\u0301', 'ǅ', 'ǆ', 'ᾈ', 'ᾀ', 'Ω', 'ω', 'Å', 'Å',
  'a', 'A', 'z', 'Z', '_', '@', '[', ']', '^', '\u0000', '\b', '$', '!', '&', '-', '/',
  '0', '9', '٦', '１', '٣', '5x', '3_k', 'aK', 'aK', 'ab', 'kK', 'ſſ', 'xΣς',
  'k!', '!k', '1K', '\nK', 'x\nk', 'k\n', 'x\nK\nx', '\n', '\r', '\r\n', '\u2028', '\u2029',
  ' ', '\t', '\v', '\f', '\u00a0', '\u0085', '\u1680', '\u180e', '\u2000', '\u200a',
  '\u200b', '\u202f', '\u205f', '\u3000', '\ufeff', '\u{10020}', '\u{1000a}', '\u{10061}',
  '\ud800', '\udfff', '\ud83d', '\ude80', '\ud83d\ud83d', '\ude80\ud83d', '\ud800🚀',
  '\u{10000}', '\u{10ffff}', '🚀', '🚀🚀', 'a🚀', '🚀\ude80', '😀', '𐐀', '𐐨', '𐐨𐐀',
];
const tests = [];
function add(patterns, modes) {
  for (const pattern of patterns) {
    for (const flags of modes) tests.push({ pattern, flags });
  }
}
add([
  '.', '^.$', '^..$', '🚀+', '^🚀+$', '^\\uD83D\\uDE80+$', '^\\ud83d$',
  '\\ude80', '[\\uD800-\\uDFFF]', '[^\\uD800-\\uDFFF]', '[\\s]', '[\\S]', '\\s',
  '\\d', '\\D', '\\w', '\\W', '\\b', '\\B', '^\\b\\w+\\b$', '\\bk\\b', '\\B[k]\\B',
  '^[A-z]$', '^[a-z]+$', '^[^a-z]+$', '[^\\Wk]', '^[\\W\\d]$', '^[a-z\\D]$',
  '^[^\\w\\s]$', '^(?:a?|b|k)+$', '^[ßΣµæᾈΩ𐐀]$', '^[iı]$', '^[Kſ]$', '^[kS]$',
], ['', 'i', 'u', 'iu', 'v', 'iv']);
add(['k', 'k|s', 'k|a$', '^k$', '$(?:)', '^(?:.|🚀)$', '^(?:k|\\s){1,3}?$'],
  ['my', 'dgimy', 'imsuy', 'gimsu', 'dgimsvy']);
add([
  '^\\u{1f680}+$', '[\\u{1f600}-\\u{1f680}]', '[😀-🚀]', '^\\u{10ffff}$',
  '\\u{d83d}\\u{de80}', '\\uD83D\\u{de80}', '[\\u{d800}-\\u{dfff}]', '[\\-]',
  '^[\\u{10400}-\\u{10427}]+$', '\\u{000212a}', '\\u{0}', '[\\b-\\t]',
], ['u', 'iu', 'v', 'iv']);
add([
  '[[a-z]--[k]]', '[[A-Z]&&[k]]', '[[a-z]&&[^s]&&[^k]]', '[[a-z]--[K]--[s]]',
  '[[\\d_]a[\\s\\w]]', '[\\w&&\\W]', '[\\W--\\s]', '[[\\W]&&[\\S]]',
  '[\\w--[A-Z]--\\d]', '[^[a-z]--[k]]', '[[^a-z]&&[^\\s]]', '[\\w&&[^\\d]]',
  '[[😀-🚀]--[🚀]]', '[\\&\\-\\!\\$\\/]', '[\\u{0}-\\u{10ffff}]',
  '[[\\s]--[\\u2000-\\u3000]]', '[\\s\\S]', '[^\\D\\d]', '[^]', '[]',
], ['v', 'iv']);

const units = input => Array.from({ length: input.length }, (_, i) => input.charCodeAt(i));
const required = { skip: message => assert.fail(message) };
const rows = inputs.map(s => '[' + units(s).join(',') + ']').join(',\n  ');
const source = tests.map(({ pattern, flags }, i) =>
  `export function r${i}(x) { return /${pattern}/${flags}.test(x); }`).join('\n');
const generated = translateJavaScript(source);
const harness = `
open Leaner.Source Leaner.Source.Local
set_option maxRecDepth 4096

def strings : List (List UInt16) := [
  ${rows}]

def patterns : List (List Value → Stmt) := [
  ${tests.map((_, i) => 'Generated.r' + i).join(',\n  ')}]

#eval do
  for f in patterns do
    let mut row := ""
    for s in strings do
      let some init := start (f [.string s]) | throw (IO.userError "invalid program")
      let ([.returned (.bool b)], .done) := machine.run 20 init
        | throw (IO.userError "unexpected completion")
      row := row.push (if b then '1' else '0')
    IO.println row
`;
const log = verify(required, generated + harness);
const actual = log.trimEnd().split(/\r?\n/);
assert.equal(actual.length, tests.length);
for (const [i, { pattern, flags }] of tests.entries()) {
  const expected = inputs.map(s => Number(new RegExp(pattern, flags).test(s))).join('');
  assert.equal(actual[i].length, inputs.length);
  for (const [j, s] of inputs.entries()) {
    assert.equal(actual[i][j], expected[j], `/${pattern}/${flags} on ${JSON.stringify(s)}`);
  }
}
console.log(JSON.stringify({
  programs: tests.length, inputs: inputs.length, cases: inputs.length * tests.length,
  source: sha256(source), generated: sha256(generated), observations: sha256(actual.join('\n')),
}));

// ECMA-262 2025 §22.2.2.9 CompileToCharSet folds each ClassSetOperand
// before intersection or subtraction. §22.2.2.7.1 CharacterSetMatcher then
// compares canonical forms. Both spellings must match. Node 22.16.0 fails
// the bare left operands, so record these separately from the replay above.
const folded = [
  ['[a--x]', '[[a]--x]', 'A'],
  ['[a&&A]', '[[a]&&A]', 'A'],
  ['\\B[[ß--[\\uD800-\\uDFFF]]]+', '\\B[[[ß]--[\\uD800-\\uDFFF]]]+', 'ẞ'],
];
const different = [];
const literals = folded.flatMap(([bare, nested, input]) => {
  assert.equal(new RegExp(nested, 'iv').test(input), true);
  if (!new RegExp(bare, 'iv').test(input)) different.push({ bare, input });
  return [[bare, input], [nested, input]];
});
const specSource = literals.map(([pattern], i) =>
  `export function f${i}(x) { return /${pattern}/iv.test(x); }`).join('\n');
const kernel = translateJavaScript(specSource) + `
open Leaner.Source Leaner.Source.Local
def result (s : Stmt) : Option Bool := do
  let init ← start s
  let ([.returned (.bool b)], .done) := machine.run 20 init | none
  return b
` + literals.map(([, input], i) =>
  `example : result (Generated.f${i} [.string [${units(input)}]]) = some true := by decide +kernel`
).join('\n');
assert.equal(verify(required, kernel).trim(), '');
console.log(JSON.stringify({
  standardChecks: literals.length, kernel: sha256(kernel), node: process.version, different,
}));
