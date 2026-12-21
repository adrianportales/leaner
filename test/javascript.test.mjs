import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { sha256 } from './baseline/observe.mjs';
import { expressions, words } from './test262/division.mjs';
import { cli, translateJavaScript as translate, verify } from './support.mjs';

function value(v) {
  if (v === undefined) return '.undefined';
  if (v === null) return '.null';
  if (typeof v === 'boolean') return '(.bool ' + v + ')';
  if (typeof v === 'bigint') return '(.bigint (' + v + '))';
  if (typeof v === 'string') {
    const units = Array.from({ length: v.length }, (_, i) => v.charCodeAt(i));
    return '(.string [' + units + '])';
  }
  assert.equal(typeof v, 'number');
  const word = Buffer.alloc(8);
  word.writeDoubleBE(v);
  return '(.number (.ofBits 0x' + word.toString('hex') + '))';
}

function returned(v) { return '(.returned ' + value(v) + ')'; }

const observer = `
open Leaner.Source.Local
def result (s : Stmt) (fuel : Nat) : Option Event := do
  let initial ← start s
  let ([event], .done) := machine.run fuel initial | none
  return event
`;

// Only these trusted fixtures run on Node. Their exact text goes to Acorn,
// including any automatic semicolon insertion and strict-mode early errors.
test('generated strict functions match Node returns, faults and binding rules', async t => {
  const fixtures = [
    ['let a; a = x; a += 3n; return a;', 7n],
    ['var x; return x;', 42],
    ['return a; if (false) { var a = 5n; }'],
    ['return NaN; let NaN;'],
    ['{ const x = 1n; x++; }', 2n],
    ['let y = 0; { const x = 3; y = x; } return x + y;', 5],
    ['x = x ?? 11n; return x;', null],
    ['return x ?? 1n / 0n;', false],
    ['return x ?? 7n;'],
    ['return x === undefined && (null == x);'],
    ['return x > (1n / 0n); let y;', 1n],
    ['return y > (1n / 0n); let y;'],
    ['return (void x, !x ? -0 : +x);', null],
    ['return +x;', 123n],
    ['return ~((x & 255n) ^ (-1n << -2n));', 128n],
    ['return (x >> 33) >>> 0;', -4],
    ['return x < 9007199254740993n && x != 9007199254740993n;', 2 ** 53],
    ['return x || -Infinity;', NaN],
    ['let i = 0n; do { ++i; if (i === 3n) break; } while (i < x); return i;', 9n],
    ['let a = 0; for (let i = 0; i < x; i++) { if (i == 2) continue; a += i; } return a;', 5],
    ['for (;;) { if (!x) break; --x; } return x;', 2n],
    ['while (x) { x--; } return x;', 2],
    ['return\n 42;'],
    ['1n / 0n; return true;'],
    ['return x + 1n;', 1],
    ['return 2n ** -1n;'],
    ['return -1e-999;'],
    ['return null;'],
    ['return Math.abs(x);', -Infinity],
    ['return Math.sign(x);', -0],
    ['return Math.round(x);', -0.5],
    ['return Math.round(x);', 0.49999999999999994],
    ['return Math.floor(x);', '-3.2'],
    ['return Math.ceil(x);', -0.01],
    ['return Math.trunc(x);', '4.6'],
    ['return Math.min(1, +0, -0, 4);'],
    ['return Math.max(-0, x);', 0],
    ['return Math.max();'],
    ['return Math.min();'],
    ['return Math.max(NaN, 1n);'],
    ['return Math.min(1n, 1n / 0n);'],
    ['return Math.imul(x, x++);', 4294967295],
    ['return Math.clz32(x);', 0x8000],
    ['return Math.round(Math.PI * Math.E);'],
    ['return Number(x, x++);', 4],
    ['return Object.is();'],
    ['let y = 0; switch (x) { case 1: y += 2; case 2: y += 3; break; default: y = -1; } return y;', 1],
    ['switch (x) { case 1: return 0; default: x++; case 3: return x; }', 2],
    ['switch (x) { case 1: return 0; default: return 2; case 3: return 3; }', 3],
    ['switch (x) { case 1: return 0; } return x;', 1n],
    ['switch (x) { case 1: const y = 3; case 2: return y; }', 1],
    ['switch (x) { case 1: const y = 3; case 2: return y; }', 2],
    ['switch (x) { case 1: let x = 5; return x; }', 1],
    ['switch (x) { case x: let x; }', 1],
    ['switch (x++) { case x++: break; case 0: break; case 1n / 0n: break; } return x;', 0],
    ['let n = 0; while (x--) { switch (x) { case 1: continue; default: n++; } } return n;', 3],
    ['return x + x++;', 3],
    ['return ++x * x--;', '4'],
    ['return x++ + x;', true],
    ['return x++ + x;', 1n],
    ['return x &&= 4;', 0],
    ['return x ??= 7;', undefined],
    ['const a = 1; return a++;'],
    ['return (x || (x = 3)) + x;', 0],
    ['return x ? (x += 3) : (x = 7);', 0],
    ['return Object.is(x, x++);', 0],
    ['return `${x}:${++x}`;', 2],
    ['return x++ + (x = x * 3);', 2],
    ['return "🚀".length;'],
    ['return "\\ud800" + x;', '\udfff'],
    ['return x[1];', '🚀'],
    ['return x[2];', '🚀'],
    ['return x.length;', undefined],
    ['return x < "\\ue000";', '🚀'],
    ['return x <= "1.5";', 1n],
    ['return x == "0x10";', 16n],
    ['return x == "01";', '1'],
    ['return x - "0x10";', '3e1'],
    ['return +x;', '\ufeff-0\u2028'],
    ['return Number(x);', 9007199254740993n],
    ['return BigInt(x);', '  -9876543211234567890 '],
    ['return BigInt(x);', '1.0'],
    ['return BigInt(x);', 0.5],
    ['return BigInt(x);', null],
    ['return Number.isNaN(x);', 'NaN'],
    ['return Number.isSafeInteger(x);', 2 ** 53],
    ['return Object.is(+x, -0);', '-0'],
    ['return Object.is(x, NaN);', NaN],
    ['return typeof x;', null],
    ['return Boolean(x);', ''],
    ['return String(x);', 1e-7],
    ['return String(x);', Number.MIN_VALUE],
    ['return "value:" + x;', 1e21],
    ['return "value:" + x;', -0],
    ['return `item=${x} (${typeof x})`;', -10000000000000000001n],
    ['let undefined = x; return undefined;', 123n],
    ['const a = true; a ||= 1n / 0n; return a;'],
    ['let a = null; a ??= 3; a &&= x; return a;', false],
    ['try { return x / 0n; } catch { return 17n; }', 4n],
    ['try { throw x; } finally { return 1; }', 'lost'],
    ['try { return 0n; } finally { throw x; }', 'fail'],
    ['try { throw 0; } catch { var y = 1n; } finally { y += 2n; } return y;'],
    ['try { return 1; } finally { x++; }', 0],
    ['let seen = 0; for (var i = 0; i < 4; i++) { try { continue; } finally { ++seen; } } return seen;'],
    ['let i, n = 0; for (i = 0; i < 5; ++i, n += i) { if (i === 2) break; } return n;'],
    ['let n = 0; for (let i = 0, j = 3; i < j; ++i, --j) n += j; return n;'],
    ['for (;;) { try { return 42; } finally { break; } } return -1;'],
    ['try { 1n / 0n; } catch { throw null; }'],
  ];
  await checkBodies(t, fixtures);
});

async function checkBodies(t, fixtures, fuel = 200) {
  const source = fixtures.map(([body], i) => 'export function f' + i + '(x) {' + body + '}').join('\n');
  await checkFunctions(t, source, fixtures.map(([, ...args], i) => ['f' + i, args]), fuel);
}

async function checkFunctions(t, source, calls, fuel = 200) {
  const module = await import('data:text/javascript;base64,' + Buffer.from(source).toString('base64'));
  let code = translate(source) + observer;
  for (const [f, args] of calls) {
    assert.equal(typeof module[f], 'function', f);
    let expected;
    try { expected = returned(module[f](...args)); }
    catch (e) {
      if (!(e instanceof Error)) expected = '(.threwValue ' + value(e) + ')';
      else {
        assert.ok([RangeError, ReferenceError, TypeError, SyntaxError, URIError].includes(e.constructor), e);
        const fault = e instanceof URIError ? 'uriError' : e.name[0].toLowerCase() + e.name.slice(1);
        expected = '(.threw .' + fault + ')';
      }
    }
    code += 'example : result (Generated.«' + f + '» [' + args.map(value) +
      ']) ' + fuel + ' = some ' + expected + ' := by decide +kernel\n';
  }
  verify(t, code);
}

test('rest parameters and strict arguments preserve the complete original argument list', async t => {
  const source = `
    export const list = (...xs) => JSON.stringify(xs);
    export function tail(x=10, ...xs) { return x + ":" + xs.join("-"); }
    export function first(x) { x = 42; return arguments[0]; }
    export function count() { return arguments.length; }
    export function defaults(x = arguments[1], y = 5) { return x; }
    export function early(x = xs.length, ...xs) { return x; }
    export function args() { return Array.isArray(arguments); }
    export function own(k) { return Object.hasOwn(arguments, k); }
    export function indexed(...xs) { let i=0; return xs[i++] + xs[i]; }
    export function data(...xs) { return [xs[0],xs.at(-1),xs.length].join(); }
    export function total() { let sum=0; for (const x of arguments) sum+=x; return sum; }
    export function inner(i) { return list(first(i++), i++, tail(i++,i++,i), count()); }
    export function recurse(n) { return n > 0 ? recurse(n-1,n,n) + arguments.length : arguments.length; }
    export function head(...xs) { const [a = 4, b = a] = xs; return b; }
    export function bounds(...xs) { return Object.hasOwn(xs,"1") && !Object.hasOwn(xs,"01"); }
  `;
  await checkFunctions(t, source, [
    ['list', []], ['list', [1, true, 'b', undefined]], ['tail', []],
    ['tail', [undefined, 3, 4, 5]], ['first', [3]], ['first', []],
    ['count', []], ['count', [undefined, null, 7]], ['defaults', [undefined, 1]],
    ['defaults', []], ['early', []], ['early', [1, 2]], ['args', []],
    ['own', ['callee']], ['own', ['0']], ['own', ['length']], ['own', ['01']],
    ['indexed', [3n, 2n]], ['data', [1, 3, 8]], ['data', []],
    ['total', [2, 5, 7]], ['inner', [2]], ['recurse', [2]],
    ['head', []], ['head', [2, 3]], ['bounds', [null, undefined]],
  ]);
});

test('dynamic exponentiation converts both operands and separates Math.pow from BigInt power', async t => {
  await checkFunctions(t, `
    export function power(x,y) { return x ** y; }
    export function math(x,y) { return Math.pow(x,y); }
    export function assign(x,y) { x **= y; return x; }
    export function order(x) { return x ** ++x; }
    export function late(x) { return Math.pow(x,2,1n/0n); }
    export function assoc() { return 2 ** 3 ** 2; }
    export function omitted() { return Math.pow(); }
  `, [
    ['power', [2n, 13n]], ['power', [-2n, -1n]], ['power', [2, 2n]], ['power', [2n, 2]],
    ['math', [2n, 3n]], ['assign', [3n, 4n]], ['assign', [5, -2]], ['order', [3]],
    ['order', [2n]], ['late', [1n]], ['assoc', []], ['omitted', []],
    ...['math', 'power'].flatMap(fn => [
      [-2, 7], ['2', '4'], [false, -1], [-0, 3], [-0, -3], [-0, -0.5],
      [Infinity, 0], [-Infinity, -3], [-Infinity, 0.5], [NaN, -0], [1, Infinity],
      [-1, Infinity], [-1, -Infinity], [-10, 0.5], [9, 0.5], [2, -1074], [2, 1024],
    ].map(args => [fn, args])),
  ]);
  // V8 selects the neighboring value for this implementation-approximated
  // operation. Fix the model's choice independently of the Node release.
  const code = translate('export function f(){return 0.5 ** -0.5;}');
  verify(t, code + observer + 'example : result (Generated.f []) 20 = some ' +
    returned(1.4142135623730951) + ' := by decide +kernel\n');
});

test('spreading into intrinsics preserves empty argument lists and trailing effects', async t => {
  await checkBodies(t, [
    ['return Math.max(...x);', '13'],
    ['return Math.min(...[]);'],
    ['return Math.min(...[0,-0]);'],
    ['return Math.min(...[NaN,1n]);'],
    ['return Math.min(...[1n], 1n/0n);'],
    ['return Math.max(...new Int8Array([255,2,3]));'],
    ['return String.fromCodePoint(...[65,128640]);'],
    ['return String.fromCharCode(...[65537, 65]);'],
    ['return String.fromCodePoint(...[-1],1n/0n);'],
    ['return Number(...[]);'],
    ['return Number(...[undefined]);'],
    ['return String(...[]);'],
    ['return String(...[undefined]);'],
    ['return Object.is(...[-0,0]);'],
    ['return Math.imul(...[1,2,3]);'],
    ['return Math.pow(...[2,3]);'],
    ['return "abc".slice(...[1,2]);'],
    ['return x.concat(...["a", 1n],false);','a'],
    ['return x.concat(...[1n/0n]);',null],
    ['return [1,2,1].lastIndexOf(...[1]);'],
    ['return [1,2,1].lastIndexOf(...[1,undefined]);'],
    ['return [1,2,1].toString(...["/"]);'],
    ['const x1=[2,3]; return x1.join(...["|",x1[1]++]);'],
  ]);
});

test('elementary Math handles domains, signed zero and coercion before hypot', async t => {
  await checkBodies(t, [
    ['return Math.hypot();'],
    ['return Math.hypot(...[3,4,12]);'],
    ['return Math.hypot(NaN,-Infinity);'],
    ['return Math.hypot(Infinity,1n);'],
    ['return Math.hypot(1n,1n/0n);'],
    ['return Math.hypot("3",4);'],
    ['return Math.cbrt(x);', -27],
    ['return Math.cbrt(x);', -0],
    ['return Math.log1p(x);', -0],
    ['return Math.expm1(x);', -0],
    ['return Math.log2(x);', Number.MIN_VALUE],
    ['return Math.log10(x);', 1000],
    ['return Math.exp(x);', 0],
    ['return Math.exp(x);', 1],
    ['return Math.log(x);', -1],
    ['return Math.log(x);', 2],
    ['return Math.exp(x);', 1n],
    ['return Math.sinh(x);', -0],
    ['return Math.cosh(x);', 0],
    ['return Math.tanh(x);', -Infinity],
    ['return Math.asinh(x);', -0],
    ['return Math.acosh(x);', 1],
    ['return Math.atanh(x);', -1],
  ]);
  const code = translate('export function f(){return Math.tanh(0.4970496957206463);}');
  verify(t, code + observer + 'example : result (Generated.f []) 20 = some ' +
    returned(0.4597937361688819) + ' := by decide +kernel\n');
});

test('Set and Map preserve insertion order, SameValueZero and saved iterator values', async t => {
  await checkBodies(t, [
    ['return new Set([-0,0,1,1n,NaN,NaN]).size;'],
    ['return Object.is([...new Set([-0])][0],0);'],
    ['return new Set("a🚀a🚀").size;'],
    ['return new Set(x).has(undefined);', null],
    ['return new Set(x).size;', 1],
    ['return new Set().add(x).add(x).has(x);', NaN],
    ['const s = new Set([2,3]); s.add(1); s.delete(3); s.add(3); return [...s].join();'],
    ['const s = new Set([1,2]); const a = [...s,s.delete(1),...s]; return a.join();'],
    ['const s = new Set([2,3]); return s.has(2,s.clear());'],
    ['const s = new Set([2]); return s.delete(2,s.delete(2));'],
    ['const s = new Set([2,3]); return JSON.stringify(s);'],
    ['const s = new Set([2,3]); return (s.clear(),s.size);'],
    ['const s = new Set([2,3]); return new Set(s).has(2);'],
    ['const s = new Set([1n, 2n, 1n]); let n=0n; for(const v of s) n+=v; return n;'],
    ['const a = [1,2]; return new Set(a, a[1]++).has(3);'],
    ['const m = new Map([[0,-0],[-0,3],[NaN,1],[NaN,2]]); return m.get(0)+m.get(NaN)+m.size;'],
    ['const m = new Map([[1],[],[1,null]]); return m.has(undefined) && m.get(1);'],
    ['const p = ["a",1]; const m = new Map([p,["b",p[1]++]]); return [...m.values()].join();'],
    ['const m = new Map(); m.set("a",1).set("b",2); return m.get("b");'],
    ['return new Map().set(1,1n).set(1,2n).get(1);'],
    ['const m = new Map([[1,0]]); return m.delete(1) && !m.delete(1);'],
    ['const m = new Map(); m.set(); return m.has() && m.get() === undefined;'],
    ['const m = new Map([[1,2]]); m.clear(); return m.get(1);'],
    ['const m = new Map(); m.set(x,x++); return m.get(3);', 3],
    ['const m = new Map([[-0,-0]]); return Object.is(m.get(0), -0);'],
    ['const m = new Map([[-0,-0]]); return Object.is(Array.from(m.keys())[0],0);'],
    ['const m = new Map([[1,"a"],[2,"b"]]); m.delete(1); m.set(1,"c"); return Array.from(m.keys()).join();'],
    ['const m = new Map([[1,"a"],[2,"b"]]); let y=""; for(const v of m.values()) y+=v; return y;'],
    ['const m = new Map([[1,"a"],[2,"b"]]); return new Set(m.values()).has("b");'],
    ['const m = new Map([[1,1]]); return new Map(m,m.clear()).has(1);'],
    ['const m = new Map([["a",1]]); return m.get("a",1n/0n);'],
    ['return s.has(1n/0n); const s=new Set();'],
    ['return Object.hasOwn(new Map(),"size");'],
    ['return Array.isArray(new Set());'],
  ], 600);
});

test('Set algebra follows the shorter input order and treats Map operands as keys', async t => {
  await checkBodies(t, [
    ['const a=new Set([1,2,3,4]); const b=new Set([3,1]); return [...a.intersection(b)].join();'],
    ['const a=new Set([1,2]); const b=new Set([2,1]); return [...a.intersection(b)].join();'],
    ['const a=new Set([1,2]); const b=new Map([[2,0],[3,0]]); const c=a.union(b); return Array.from(c).join();'],
    ['const a=new Set([1,2]); const b=new Set([2,3]); return [...a.symmetricDifference(b)].join();'],
    ['const a=new Set([1,2]); return a.difference(a).size;'],
    ['const a=new Set([NaN,2]); return a.isSubsetOf(new Set([2,NaN,0]));'],
    ['const a=new Set([1n,2]); return a.isSupersetOf(new Set([1,2]));'],
    ['const a=new Set([1,2]); return a.isDisjointFrom(new Map([[3,2]]));'],
  ], 600);
});

test('UTC dates clip, normalize, parse and update the private time slot', async t => {
  await checkBodies(t, [
    ['return Date.UTC();'],
    ['return Date.UTC(96, 1, 29, 23, 59, 59, 999);'],
    ['return Date.UTC(0);'],
    ['return Date.UTC(2000, 12, 0, -1);'],
    ['return Date.UTC(...[2000, 1, 29]);'],
    ['return Date.UTC(1n, 1n/0n);'],
    ['return Date.parse("2000-03-01T00:30:45.125+01:00");'],
    ['return Date.parse("+010000-01-01T00:00Z");'],
    ['return Date.parse("not a date");'],
    ['return Date.parse("1970-01-01",1n/0n);'],
    ['return new Date(-0.9).getTime();'],
    ['return new Date(-1).toUTCString();'],
    ['return new Date(8640000000000000).toISOString();'],
    ['return new Date(-8640000000000000).toISOString();'],
    ['return new Date(8640000000000001).toISOString();'],
    ['return new Date(x).toJSON();', undefined],
    ['return JSON.stringify(new Date(x));', null],
    ['return JSON.stringify(new Date(x));', Infinity],
    ['return new Date(x).valueOf();', '2024-02-29'],
    ['return +new Date(12.7);'],
    ['return new Date(0n).getUTCFullYear();'],
    ['const d = new Date(0); d.setUTCHours(25, -1, 61); return d.toISOString();'],
    ['const d = new Date(0); return d.getTime(d.setTime(2000));'],
    ['const d = new Date(0); const e=new Date(d); d.setTime(1234); return +e;'],
    ['const d = new Date(NaN); return d.setUTCFullYear(1999,1,29);'],
    ['const d = new Date(-1); return d.setUTCMonth(1);'],
    ['const d = new Date(0); try { d.setTime(1n); } catch {} return d.getTime();'],
    ['const d = new Date(0); return d.setUTCSeconds(d.setTime(100),x);', 1500],
    ['return d.getTime(1n/0n); const d = new Date(0);'],
    ['switch (x) { case 1: const d = new Date(0); case 2: return d.getUTCDay(); }', 1],
    ['switch (x) { case 1: const d = new Date(0); case 2: return d.getUTCDay(); }', 2],
  ]);
  // The local time zone is explicitly UTC. ECMA-262 §21.4.4.33
  // converts the supplied day before testing whether the time is NaN.
  const code = translate('export function local(){return new Date(2020,1,29).toISOString();}' +
    'export function invalid(){return new Date(NaN).setUTCMonth(1,2n);}');
  verify(t, code + observer + 'example : result (Generated.local []) 60 = some ' +
    returned('2020-02-29T00:00:00.000Z') + ' := by decide +kernel\n' +
    'example : result (Generated.invalid []) 60 = some (.threw .typeError) := by decide +kernel\n');
});

test('trigonometry preserves signed axes and evaluates arguments before conversion', async t => {
  await checkBodies(t, [
    ['return Math.sin(x);', -0],
    ['return Math.sin(x);', Number.MAX_VALUE],
    ['return Math.cos(x);', -Infinity],
    ['return Math.cos(x);', '1'],
    ['return Math.tan(Math.PI / 4);'],
    ['return Math.asin(x);', -1],
    ['return Math.asin(x);', 2],
    ['return Math.acos(x);', null],
    ['return Math.atan(x);', -Infinity],
    ['return Math.atan2(...[x,-0]);', -0],
    ['return Math.atan2(-0,x);', Infinity],
    ['return Math.atan2(-Infinity,x);', -Infinity],
    ['return Math.atan2(x,x++);', 1],
    ['return Math.atan2(x);', 1],
    ['return Math.atan2(x,1n/0n);', 1n],
    ['return Math.atan2(1,x);', 1n],
    ['return Math.cos();'],
  ]);
  // The approximation can differ by a binary64 step from the host libm.
  const code = translate('export function f(){return Math.atan(Math.PI);}' +
    'export function g(){return Math.atan2(3 * Number.MIN_VALUE,2);}');
  verify(t, code + observer + 'example : result (Generated.f []) 20 = some ' +
    returned(1.2626272556789118) + ' := by decide +kernel\n' +
    'example : result (Generated.g []) 20 = some ' +
    returned(Number.MIN_VALUE) + ' := by decide +kernel\n');
});

test('spread captures each iterable before the next element or call argument', async t => {
  await checkFunctions(t, `
    function collect(...xs) { return xs.join("|"); }
    function sum(a,b,c) { return a+b+c; }
    export function mixed(x) { const a=[1,2]; return collect(0,...a,a[0]++, ...a, ...x); }
    export function nested(x) { return sum(...[...[1,2],x++],x++); }
    export function pass() { return collect(...arguments); }
    export function missing(x) { return sum(...x); }
    export function abrupt(x) { return collect(...x,1n/0n); }
    export function count(x) { return [...x].length; }
    export function tail(start,...rest) { return [...rest, start].join(":"); }
  `, [
    ['mixed', ['A🚀\ud800']], ['nested', [8]], ['pass', [1, null, 2, 'hey']],
    ['missing', ['a']], ['missing', ['abc']], ['abrupt', [123]], ['abrupt', ['']],
    ['count', ['🪁']], ['count', [null]], ['tail', [3, 'a', true, 'b']],
  ]);
});

test('split, dense array copies and in-place transformations respect receiver and argument order', async t => {
  await checkBodies(t, [
    ['return x.split("::").join("|");', '::ab::cd::'],
    ['return x.split("").join(" ");', 'a🚀b'],
    ['const a = x.split(","); return a[1] + a.at(-1) + a.length;', 'a,b,c'],
    ['const [a,b="fallback"] = x.split(":",1); return a+b;', 'foo:bar'],
    ['return x.split(undefined, 0).length;', 'abc'],
    ['return x.split("", 2n).join();', 'a'],
    ['return x.split(1n / 0n).length;', null],
    ['return x.split(1n / 0n).length;', 3],
    ['return x.split("x").length;', false],
    ['const a=x.split("x"); return Object.hasOwn(a,"1") && Array.isArray(a);', 'xx'],
    ['return JSON.stringify(x.split("").slice(1,-1));', 'A🚀B'],
    ['const a=[1,2,3]; const b=a.slice(0,(a[0]=2)); a[0]=8; return b.join();'],
    ['const a=[1,2]; return a.concat(a,a[0]++, ...a, [0]).join();'],
    ['const a=[1,2]; return a.concat(...a, a[0]++).join();'],
    ['const a=x.split("/"); a.reverse(); return a.join(" ");', '/ab/cd'],
    ['const a=[3,1,2]; return a.reverse().fill(7,1,2).join() + a[0];'],
    ['const a=[1,2,3,4]; a.copyWithin(1,0,3); return a.toString();'],
    ['const a=[1,2,3]; a.fill((a[0]=7),1); return a.join();'],
    ['const a=[3,"12",undefined,null,true]; a.sort(); return JSON.stringify(a);'],
    ['return [1,2].sort(null).length;'],
    ['const a=[10,2,1,undefined]; return a.toSorted().join() + "-" + a.join();'],
    ['const a=[1,2,3]; return a.toReversed().with(-1,9).join() + a[0];'],
    ['const a=["a","b","c"]; const b=a.toSpliced(-2,1,..."x🚀"); return b.join();'],
    ['return [1,2].with(-3,7).length;'],
    ['const a=[1,2]; return a.slice(1n,1n/0n).length;'],
    ['return Array.of(1,2,...x).slice(1).join();', '𝄞'],
    ['return Array.from(x).join(":");', 'a🚀b'],
    ['return Array.from(x).length;', 3],
    ['return Array.from(null).length;'],
    ['const a=new Int8Array([255,2]); return Array.from(a).join();'],
    ['switch(x){case 1:const a="a.b".split(".");case 2:return a.join();}', 1],
    ['switch(x){case 1:const a="a.b".split(".");case 2:return a.join();}', 2],
  ]);
});

test('resizing dense arrays preserves removed elements, order, length and live iteration', async t => {
  await checkBodies(t, [
    ['const a=[]; return a.pop();'],
    ['const a=[]; return a.shift();'],
    ['const a=[]; return a.push(x, x++) + ":" + a.join();', 3],
    ['const a=[1,2]; return a.unshift(4,3) + ":" + a.join();'],
    ['const a=[1]; a.push(2,3); return a.shift() + a.pop() + a[0];'],
    ['const a=[1,2,3]; const b=a.splice(1,1,4,5); return a.join()+"|"+b.join();'],
    ['const a=[1,2,3]; return a.splice(-2).join()+"|"+a.join();'],
    ['const a=[1,2,3]; return a.splice().length + a.length;'],
    ['const a=[1,2,3]; return a.splice(undefined).join();'],
    ['const a=[1,2,3]; a.splice(2,undefined,4); return a.join();'],
    ['const a=[1,2]; return a.push(...a, a.pop()) + ":" + a.join();'],
    ['const a=[1,2]; return a.pop(a.push(7)) + ":" + a.join();'],
    ['const a=[1,2]; try { a.splice(0n,1); } catch {} return a.join();'],
    ['const a=[1,2]; try { a.push(a.pop(),1n/0n); } catch {} return a.join();'],
    ['const a=[1,2]; let t=0;for (const v of a){if (v===1) a.push(3);t+=v;}return t;'],
    ['const a=[1,2,3]; let t=0;for(const v of a){t+=v; a.pop();}return t;'],
    ['const a=x.split(""); a.unshift(1); return a.reverse().join();', 'abc'],
    ['const a=[1,2]; a.push(a.shift()); return Object.hasOwn(a,"1");'],
    ['return [3,1,2].pop();'],
    ['const a=[1,2]; a.unshift(...x); return a.join();', '😊'],
  ]);
});

test('array folds and searches preserve callback scope, early exits and fault paths', async t => {
  await checkBodies(t, [
    ['return [1,2,3].reduce((acc,v)=>acc+v, x);', 4],
    ['return [1n,3n,8n].reduceRight((a,b)=>a-b);'],
    ['return ["a","b"].reduce((s,v,i,a)=>s+v+i+a.length,"");'],
    ['return [].reduce((a,b)=>a+b);'],
    ['return [].reduce((a,b)=>a+b,undefined);'],
    ['return [1].reduce((a,b)=>a+b,undefined);'],
    ['return [1].reduceRight(()=>1n/0n);'],
    ['return [].some(()=>1n/0n);'],
    ['return [].every(()=>1n/0n);'],
    ['return [1,2,3].some(v=>v===1 || 1n/0n);'],
    ['return [1,2,3].every(v=>v!==1 && 1n/0n);'],
    ['return [1,2,3].find((v,i,a)=>v===a[i] && i===1);'],
    ['return [1,2,3].findLast(v=>v<3);'],
    ['return [1,2,3].findLastIndex(v=>v<3);'],
    ['return [1,2,3].findIndex(v=>v===0);'],
    ['return [1,2].findLast(()=>false);'],
    ['return [1,2].some(()=>{throw 7;});'],
    ['const a=[1,2];return a.find((v,i)=>{ a[0]=9; return true; });'],
    ['return new Int8Array([255,3]).reduce((a,b)=>a+b);'],
    ['return [1,2].some(v=>true, 1n/0n);'],
  ], 600);
});

test('callbacks capture outer bindings and visit live elements below the initial length', async t => {
  await checkBodies(t, [
    ['const a=[x,2,3]; return a.map((v,i)=>v+i).join();', 5],
    ['return [1,2,3].filter(v=>v%2).map(v=>v*2).reduce((a,b)=>a+b,0);'],
    ['let t=0; [1,2].forEach(v=>{t+=v;}); return t;'],
    ['let t=0;const a=[2,3];a.forEach((v,i)=>{if(!i)a.push(9);t+=v;});return t+a.length;'],
    ['const a=[1,2,3];let t=0;a.forEach(v=>{a.pop();t+=v;});return t;'],
    ['const a=[1,2,3]; return a.findIndex(v=>{a.pop();return v===undefined;});'],
    ['const a=[1,2,3]; return a.filter(v=>{a.pop();return true;}).join();'],
    ['const a=[1,2]; return a.map((v,i,self)=>{self[1]=7;return v;}).join();'],
    ['const a=[1,2]; return a.map((v,i)=>{let x=v;try{return x++;}finally{x=9;}}).join();'],
    ['return [1,2].map(v=>{try{return v;}finally{if(v===1)return 7;}}).join();'],
    ['return [1,2].map(function(v){return v+1;}).join();'],
    ['const a=[1,2];let b=[];a.forEach(x=>b.push(x+1));return b.join();'],
    ['let n=2;const a=[1,2].map(n=>n++);return a.join()+n;'],
    ['return [1,2].map(i=>[3,4].reduce((a,b)=>a+b,i)).join();'],
    ['return x.split("").filter(v=>v!=="a").join();','abc'],
    ['const a=[1,2]; return a.map(x=>arguments[0]+x).join();', 9],
    ['let t=0; try{[1,2].forEach(v=>{t+=v;throw v;});}catch{}return t;'],
    ['return [].map(x=>x).length;'],
  ], 900);
});

test('own keys and values use enumeration order and string indices are code units', async t => {
  await checkBodies(t, [
    ['const a={z:1,2:2,1:3,y:4,z:5}; return Object.keys(a).join();'],
    ['const a={z:1,2:2,1:3,y:4,z:5}; const v=Object.values(a); a.z=0; return v.join();'],
    ['return Object.keys([false,undefined,null]).join();'],
    ['return Object.values(new Uint8Array([255,42])).join();'],
    ['return Object.values(x).join("=");', 'a🚀b'],
    ['return Object.keys(x).join();', true],
    ['return Object.keys(x).length;', undefined],
    ['let s="";for (const k in {b:1,3:2,1:1,"01":9,a:0}) s+=k;return s;'],
    ['let s="";for (const k in [1,2,3]) s+=k;return s;'],
    ['let s="";for (const k in x) s+=k;return s;', '🚀'],
    ['let s="";for (const k in x) s+=k;return s;', null],
    ['for(var k in x){} return k;', 'abc'],
    ['for(const k in {k}) return k;'],
    ['let i=0;next:for (let k in x.split(",")) { if (k === "1") continue next; i++; } return i;', 'a,b,c'],
  ]);
});

test('dense arrays and records preserve initialization, updates and array iteration', async t => {
  await checkBodies(t, [
    ['const a = [x++, ++x, x]; return a[0] + a[1] + a[2];', 3],
    ['const a = [x]; a[0] += a[0]++; return a[0];', 4n],
    ['const a = [x]; a[0] ??= 7; return ++a[0];', null],
    ['const a = []; return a.length + ":" + a[2];'],
    ['const a = [1n, 2n]; return a[1n];'],
    ['const a = [true, -0]; return a["1"];'],
    ['const a = [1, 2, 3]; return a.at(x);', '-1.5'],
    ['const a = [1, 2, 3]; return a.at(x);', NaN],
    ['const a = [1, 2, 3]; return a.at(x);', -Infinity],
    ['return [7, 9].at(0, x++);', 3],
    ['return [].at(2n);'],
    ['return [1].at(2n, 1n / 0n);'],
    ['return [2, 1n / 0n][0];'],
    ['return arr[0]; const arr = [1];'],
    ['const arr = [3, arr[0]]; return arr[1];'],
    ['const arr = [3, arr[0] = 1n / 0n]; return arr[1];'],
    ['let a = [1, 2]; { const a = 42; x = a; } return a[0] + x;'],
    ['const a = {x, y: 2n}; a.x *= a.y; return a.x;', 17n],
    ['const r = {p: x++, p: x++, "s p": 10}; r.p += r["s p"]; return r.p + x;', 1],
    ['return ({ 1: x, name: "ok" })[1];', true],
    ['const a = {length: null}; a.length ||= x; return a.length;', 2n],
    ['switch (x) { case 1: const a = [2]; case 2: return a[0]; }', 1],
    ['switch (x) { case 1: const a = [2]; case 2: return a[0]; }', 2],
    ['let n = 0; for (const v of [1,2,3]) n += v; return n;'],
    ['const a = [1, 2, 3]; let n = 0; for (const v of a) { a[1] = 8; n += v; } return n;'],
    ['let n = 0n; for (let v of [2n, 3n, 7n]) { if (v === 3n) continue; n += ++v; } return n;'],
    ['for (var y of [x, 2, 3]) { if (y === 2) break; } return y;', -1],
    ['let n; for (n of [1, 2]) {} return n;'],
    ['for (const v of [1]) { v++; }'],
    ['for (let x of [x]) return x;', 7],
    ['for (const v of [1]) { let v = 42; return v; }'],
    ['for (let v of [1, 1n / 0n]) return v;'],
    ['for (let i = 0, a = [3, 4]; i < a.length; i++) x += a.at(i); return x;', 1],
    ['for (var y of []) return y; return y;'],
    ['const a = [3, 4, 5]; for (let i = 0; i < a.length; ++i) x += a[i]; return x;', -1],
    ['const a = [1n, 3n]; let i = 0; return a[i++] + a[i];'],
    ['let i = 0n; i += 1n; return [3n, 9n][i];'],
    ['const a = [2]; return a[+x];', -0],
    ['const a = [2]; return a[+x];', 0.25],
    ['const a = [2]; return a[+x];', 'map'],
    ['const a = [2]; return a[x++];', '0'],
    ['const a = [2]; return a[-1];'],
    ['const a = [2]; return a[+x];', 1n],
    ['let y = ""; for (let i = 0; i < x.length; i += 1) y += x[i]; return y;', 'A🚀B'],
    ['return x[1n];', '🚀'],
    ['return x[-1];', 'cat'],
    ['return x[1.5];', 'cat'],
    ['return x[+1n];', null],
    ['return arr[+1n]; const arr = [2];'],
    ['const a = [2], i = 0; { let i = 3; x = a[i]; } return a[i];', 7],
  ]);
});

test('step exhaustion preserves a resumable state, separate from completion', t => {
  verify(t, translate('export default () => { while (true) {} };') + observer + `
example : result (Generated.«default» []) 50 = none := by decide
`);
});

function pinned(file, digest) {
  const data = readFileSync(new URL('./test262/' + file + '.json', import.meta.url));
  assert.equal(sha256(data), digest);
  return JSON.parse(data);
}

test('compiled JavaScript replays the pinned division and conversion rows including undefined', t => {
  const conversions = pinned('conversions', '6283bec086e59894fae87317f416d448f57a48d8b644df81d946ba7ea7c07e38');
  const rows = expressions.map(([, expr, expected]) => [expr,
    Buffer.from(words[expected], 'hex').readDoubleBE()]);
  for (const [, input, signed, unsigned] of conversions) {
    rows.push([input + ' | 0', signed], [input + ' >>> 0', unsigned]);
  }
  assert.equal(rows.length, 144);
  const source = rows.map(([expr], i) => 'export const v' + i + ' = () => ' + expr + ';').join('\n');
  let code = translate(source) + observer;
  for (const [i, [, expected]] of rows.entries()) {
    code += 'example : result (Generated.v' + i + ' []) 3 = some ' +
      returned(expected) + ' := by decide +kernel\n';
  }
  verify(t, code);
});

test('exact-byte proofs reject changed source, instructions, parameter binding and export', t => {
  const formula = readFileSync(new URL('../examples/javascript/FormulaExample.lean', import.meta.url), 'utf8');
  const grant = readFileSync(new URL('../examples/javascript/Grant.lean', import.meta.url), 'utf8');
  const negate = readFileSync(new URL('../examples/javascript/Negate.lean', import.meta.url), 'utf8');
  const price = readFileSync(new URL('../examples/javascript/Pricing.lean', import.meta.url), 'utf8');
  const safe = readFileSync(new URL('../examples/javascript/Safe.lean', import.meta.url), 'utf8');
  const budget = readFileSync(new URL('../examples/javascript/Budget.lean', import.meta.url), 'utf8');
  const access = readFileSync(new URL('../examples/javascript/Access.lean', import.meta.url), 'utf8');
  const revenue = readFileSync(new URL('../examples/javascript/Revenue.lean', import.meta.url), 'utf8');
  const same = readFileSync(new URL('../examples/javascript/Same.lean', import.meta.url), 'utf8');
  const strict = readFileSync(new URL('../examples/javascript/Strict.lean', import.meta.url), 'utf8');
  const integer = readFileSync(new URL('../examples/javascript/SafeInteger.lean', import.meta.url), 'utf8');
  const early = readFileSync(new URL('../examples/javascript/SafeDivide.lean', import.meta.url), 'utf8');
  const product = readFileSync(new URL('../examples/javascript/Product.lean', import.meta.url), 'utf8');
  const invoice = readFileSync(new URL('../examples/javascript/Invoice.lean', import.meta.url), 'utf8');
  const add = readFileSync(new URL('../examples/javascript/Addition.lean', import.meta.url), 'utf8');
  const difference = readFileSync(new URL('../examples/javascript/Difference.lean', import.meta.url), 'utf8');
  const iterative = readFileSync(new URL('../examples/javascript/Iterative.lean', import.meta.url), 'utf8');
  const triangle = readFileSync(new URL('../examples/javascript/Triangle.lean', import.meta.url), 'utf8');
  const coalesce = readFileSync(new URL('../examples/javascript/Coalesce.lean', import.meta.url), 'utf8');
  const guarded = readFileSync(new URL('../examples/javascript/Guarded.lean', import.meta.url), 'utf8');
  const loose = readFileSync(new URL('../examples/javascript/DefaultIfNull.lean', import.meta.url), 'utf8');
  const sum = readFileSync(new URL('../examples/javascript/Summation.lean', import.meta.url), 'utf8');
  const divide = readFileSync(new URL('../examples/javascript/ChainedDivision.lean', import.meta.url), 'utf8');
  for (const original of [
    add, difference, iterative, triangle, coalesce, guarded, loose, sum, divide,
    formula, grant, negate, price, safe, budget, access, revenue, same, strict, integer, early, product, invoice,
  ]) {
    if (verify(t, original) === null) return;
  }
  const mutations = [
    [sum, '46, 46, 46, 118', '46, 46, 118'],
    [sum, '.arraySize', '.arrayLength'],
    [sum, '.unary .inc', '.unary .dec'],
    [sum, '.drop (.stored "#actual") 0', '.drop (.stored "#actual") 1'],
    [sum, '"total" "value" 0 .add', '"value" "total" 0 .add'],
    [sum, '.assign "total" (.bin .add', '.assign "total" (.bin .sub'],
    [divide, '100 .div «divideBy»', '100 .rem «divideBy»'],
    [divide, '.lit (.bigint 100)', '.lit (.bigint 0)'],
    [coalesce, '63, 63', '124, 124'],
    [coalesce, '.coalesce (.read', '.orElse (.read'],
    [coalesce, '.binary .coalesce', '.binary .orElse'],
    [loose, '.binary .eq', '.binary .strictEq'],
    [loose, '.read "fallback") (.read "value"', '.read "value") (.read "fallback"'],
    [guarded, '.andThen (.read', '.orElse (.read'],
    [guarded, '.binary .div', '.binary .rem'],
    [guarded, '"divisor" (some "amount")', '"amount" (some "divisor")'],
    [access, '.binary .andThen', '.binary .orElse'],
    [budget, '.binary .ge', '.binary .gt'],
    [formula, '[101, 120', '[100, 120'],
    [formula, '.bin .mul', '.bin .sub'],
    [formula, '.binary .add', '.binary .sub'],
    [formula, '"compute42"', '"compute43"'],
    [grant, 'args[1]?', 'args[0]?'],
    [grant, '.bin .le', '.bin .lt'],
    [budget, 'args[1]?', 'args[0]?'],
    [budget, '"balance" "cost"', '"cost" "balance"'],
    [budget, '.compare .ge', '.compare .gt'],
    [safe, '.bin .strictEq', '.bin .lt'],
    [safe, '.choose .strictEq', '.choose .ne'],
    [safe, '98, 32, 61, 61', '98, 32, 33, 61'],
    [price, '98, 32, 42', '98, 32, 43'],
    [price, '.bin .add', '.bin .sub'],
    [price, '"total"', '"other"'],
    [negate, '.negated', '.unary .bitNot'],
    [access, '38, 38', '124, 124'],
    [access, '.two "active" "blocked"', '.two "blocked" "active"'],
    [access, '.conj', '.disj'],
    [access, '.andThen', '.orElse'],
    [revenue, '.declare "total" false', '.declare "total" true'],
    [revenue, '.bound', '.first'],
    [same, '.sameValue (.read', '.bin .strictEq (.read'],
    [same, '.declare "#1" false', '.declare "#1" true'],
    [strict, '.bin .strictEq', '.sameValue'],
    [strict, '"right" .strictEq', '"right" .strictNe'],
    [integer, '.unary .isSafeInteger', '.unary .isInteger'],
    [integer, '"value" .isSafeInteger', '"value" .isFinite'],
    [integer, 'args[0]?', 'args[1]?'],
    [early, '.early', '.ifElse'],
    [early, '.ret (.lit (.bigint 0))', '.ret (.lit (.bigint 1))'],
    [early, '.bin .div', '.bin .mul'],
    [product, '.bin .mul', '.bin .add'],
    [invoice, '.withFunction "product"', '.withFunction "other"'],
    [invoice, '.bin .mul', '.bin .div'],
    [invoice, '.call "#2" "product"', '.call "#2" "other"'],
    [invoice, '[(.read "#0"), (.read "#1")]', '[(.read "#1"), (.read "#0")]'],
    [invoice, '.binary .add', '.binary .sub'],
    [add, '(some "right")', '(some "left")'],
    [difference, '50, 41, 32, 45', '51, 41, 32, 45'],
    [difference, '.ofBits 0x4000000000000000', '.ofBits 0x4000000000000001'],
    [difference, '(.number 0x4000000000000000)', '(.bigint 2)'],
    [iterative, '.bin .gt', '.bin .ge'],
    [iterative, '.unary .dec', '.unary .inc'],
    [iterative, '.mul .postfix', '.mul .predec'],
    [triangle, '.bin .add', '.bin .mul'],
    [triangle, '"total" 0 .add', '"total" 1 .add'],
    [revenue, '.bin .mul', '.bin .add'],
    [revenue, '"count" "total"', '"total" "count"'],
  ];
  // Each original above must elaborate by itself. For the negative tests,
  // share import work, isolate declarations and require a proof failure
  // inside every individual changed certificate.
  for (let i = 0; i < mutations.length; i += 6) {
    checkMutations(mutations.slice(i, i + 6));
  }
});

test('heap certificates reject edited bytes, instructions, alias reads, source spans and answers', t => {
  const read = name => readFileSync(new URL('../examples/javascript/' + name + '.lean', import.meta.url), 'utf8');
  const update = read('CertifiedUpdate');
  const division = read('CertifiedDivision');
  const closure = read('CertifiedClosure');
  const negate = read('CertifiedNegate');
  const pixel = read('CertifiedPixel');
  if (verify(t, update) === null) return;
  // Even returning the other reference to the same object changes the
  // actual generated program and must invalidate this witness.
  checkMutations([
    [update, '101, 120, 112, 111', '100, 120, 112, 111'],
    [update, '.read "alias"', '.read "box"'],
    [update, 'some (0, 7, 138)', 'some (0, 6, 138)'],
  ]);
  checkMutations([
    [update, 'box = { value: start }', 'box = { value: delta }'],
    [update, '.entry ts_program "update" args', '.entry ts_program "update" []'],
    [update, 'start + delta', 'start - delta'],
  ]);
  checkMutations([
    [closure, '.read "bump"', '.read "n"'],
    [negate, '.logicalNot', '.typeOf'],
    [division, '.binary .div', '.binary .rem'],
  ]);
  checkMutations([
    [pixel, '47, 47, 32, 70', '47, 47, 32, 71'],
    [pixel, '.binary .mul', '.binary .add'],
    [pixel, '(.literal 4)', '(.literal 8)'],
  ]);
  checkMutations([
    [pixel, 'ts_v0 * ts_v2', 'ts_v0 * ts_v1'],
    [pixel, '.reserve "pixel" false', '.reserve "pixel" true'],
    [pixel, '(.ref "width")', '(.ref "column")'],
  ]);
});

function checkMutations(mutations) {
  const imports = new Set();
  const cases = [];
  for (const [original, from, to] of mutations) {
    const changed = original.replace(from, to);
    assert.notEqual(changed, original);
    const lines = changed.split('\n');
    while (lines[0].startsWith('import ')) imports.add(lines.shift());
    cases.push({ lines, from });
  }
  const input = [...imports];
  const ranges = cases.map(({ lines, from }, index) => {
    input.push('namespace Mutation' + index);
    const first = input.length + 1;
    input.push(...lines);
    const last = input.length;
    input.push('end Mutation' + index);
    return { first, last, from };
  });
  const run = spawnSync(process.env.LEAN || 'lean', ['--stdin'], {
    env: { ...process.env, LEAN_PATH: resolve('.lake/build/lib/lean') },
    encoding: 'utf8', timeout: 60_000, maxBuffer: 16 * 1024 * 1024, input: input.join('\n'),
  });
  assert.ifError(run.error);
  const log = run.stdout + run.stderr;
  assert.equal(run.status, 1, log);
  const errors = [...log.matchAll(/^<stdin>:(\d+):\d+: error:.*(?:type mismatch|decide|failed)/gmi)];
  for (const { first, last, from } of ranges) {
    assert.ok(errors.some(([, n]) => first <= Number(n) && Number(n) <= last),
      'Missing rejection for ' + from + '\n' + log);
  }
}

test('direct calls preserve recursion, argument order, caller scope and exceptions', async t => {
  const source = `
    export function factorial(n) { return n === 0n ? 1n : n * factorial(n - 1n); }
    function even(n) { return n === 0 || odd(n - 1); }
    const odd = n => n !== 0 && even(n - 1);
    export { odd as parity };
    function combine(a, b) { return a * 10 + b; }
    function first(x) { return x; }
    function empty(x) { x++; }
    function fail() { throw 'stop'; }
    export function order(x) { return combine(x++, ++x) + x; }
    export function extra() { return first(17n, fail()); }
    export function less() { return combine(2); }
    export function unused(x) { return first(x, 1n / 0n); }
    export function caught(x) {
      try { return fail(); } catch { x += 2n; }
      return first(x);
    }
    export function isolated(x) { empty(x); return x; }
    export function skipped() { return false && fail(); }
    export function nested(n) { return first(combine(first(n), first(n + 1))); }
    export function loop(n) { while (first(n--)) { if (first(n)) continue; } return n; }
    export function repeat(n) { do { if (first(n)) continue; } while (first(--n)); return n; }
    export function sequence(x) { return (x += first(x++), first(x)); }
    export function before() { return 1n / 0n + fail(); }
    export function after() { return fail() + 1n / 0n; }
    export default n => even(n);
  `;
  const module = await import('data:text/javascript;base64,' + Buffer.from(source).toString('base64'));
  const inputs = { factorial: [6n], parity: [5], order: [1], extra: [], less: [], unused: [false],
    caught: [2n], isolated: [4n], skipped: [], nested: [8], loop: [3], repeat: [2], sequence: [5],
    before: [], after: [], default: [4] };
  assert.deepEqual(Object.keys(module).sort(), Object.keys(inputs).sort());
  let code = translate(source) + observer;
  for (const [name, args] of Object.entries(inputs)) {
    let expected;
    try { expected = returned(module[name](...args)); }
    catch (e) {
      if (e instanceof RangeError) expected = '(.threw .rangeError)';
      else { assert.equal(e, 'stop'); expected = '(.threwValue ' + value(e) + ')'; }
    }
    code += 'example : result (Generated.«' + name + '» [' + args.map(value) +
      ']) 800 = some ' + expected + ' := by decide +kernel\n';
  }
  verify(t, code);
});

test('UTF-16 methods, code point iteration and argument order match Node', async t => {
  await checkBodies(t, [
    ['return x.charAt(1);', 'a🚀z'],
    ['return x.charCodeAt(2);', 'a🚀z'],
    ['return x.codePointAt(1);', 'a🚀z'],
    ['return x.codePointAt(3);', 'a🚀'],
    ['return x.at(-1);', '🚀'],
    ['return x.slice(-4, -2);', '12345'],
    ['return x.substring(4, 1);', '12345'],
    ['return x.substring(1n);', '12345'],
    ['return x.indexOf("aa", 1);', 'aaaa'],
    ['return x.lastIndexOf("aa", NaN);', 'aaaa'],
    ['return x.includes("🚀", -1);', 'a🚀z'],
    ['return x.startsWith(123n, 2);', 'ab123z'],
    ['return x.endsWith("c", 3);', 'abcd'],
    ['return x.trim();', '\ufeff\tHi\u00a0\u2029'],
    ['return x.trimStart().trimEnd();', ' \t word\n '],
    ['return x.isWellFormed();', '\ud801\udc00\ud800'],
    ['return x.toWellFormed().isWellFormed();', '\ud801\udc00\ud800'],
    ['return x.toWellFormed();', '\ud801\udc00\ud800'],
    ['return x.concat("!", 1n, null);', 'a'],
    ['return x.toString();', -0],
    ['return x.valueOf();', 9n],
    ['return x.trim(1n / 0n);', null],
    ['return x.trim(1n / 0n);', 1],
    ['return x.trim();', 1],
    ['return x.charAt(1n, 1n / 0n);', 'abc'],
    ['return x.charAt((x = "b", 0));', 'abc'],
    ['return String.fromCodePoint(65, 0x1f680, 0xd800);'],
    ['return String.fromCodePoint(0x110000);'],
    ['return String.fromCodePoint(0x110000, 1n);'],
    ['return String.fromCharCode(-1, 0x10002, 0xd83d, 0xde80, NaN);'],
    ['return String.fromCharCode(1n, 1n / 0n);'],
    ['let n = 0; for (const c of x) n++; return n;', '🚀a\ud800b'],
    ['let n = ""; for (let c of x) { n += c + "!"; c = ""; } return n;', '🚀a\ud800b'],
    ['let n = ""; for (const c of x) { if (c.length > 1) continue; n += c; } return n;', 'a🚀b'],
    ['for (const c of x) { return c; }', undefined],
    ['for (const c of x) { return c; }', 1n],
    ['for (const x of x) { return x; }', 'abc'],
  ]);
});

test('labels direct loop updates and survive switch, catch and finally', async t => {
  await checkBodies(t, [
    ['outer: { x++; break outer; x++; } return x;', 1],
    ['outer: { try { return 1; } finally { break outer; } } return x;', 3],
    ['outer: if (x) { inner: { break outer; } return 4; } return 5;', true],
    ['outer: while (x) { for (;;) { x--; continue outer; } } return x;', 3],
    ['a: b: for (let i = 0; i < 3; ++i) { x++; if (i) continue a; continue b; } return x;', 1],
    ['a: for (let i = 0; i < 3; i++) { try { break a; } finally { ++x; continue a; } } return x;', 1],
    ['a: for (let i = 0; i < 3; ++i) { for (;;) { switch (i) { case 1: break a; default: x++; continue a; } } } return x;', 2],
    ['a: do { if (x < 0) break a; continue a; } while (x--); return x;', 3],
    ['a: for (const n of [1,2,3]) { if (n === 2) continue a; x += n; } return x;', 4],
    ['a: for (const n of "xyz") { if (n === "y") break a; x += n; } return x;', ''],
    ['a: for (;;) { try { throw 1; } catch { break a; } finally { x++; } } return x;', 7],
    ['a: { break a; var z = 1; } return z;'],
  ]);
});

test('prefix parsers, numeric powers, rounding and BigInt widths', async t => {
  await checkBodies(t, [
    ['return parseInt(x);', '  \u00a0-0xFf and more'],
    ['return parseInt(x, 2);', '+10102'],
    ['return Number.parseInt(x, 36);', 'Zebra!'],
    ['return parseInt(x, 1);', '123'],
    ['return parseInt(x, 10);', '-000.3'],
    ['return parseInt(1001n, x);', 2],
    ['return parseInt("0x10", x);', 1n],
    ['return parseInt(x, 10, 1n / 0n);', '42'],
    ['return parseFloat(x);', '-1.2E+6ms'],
    ['return Number.parseFloat(x);', '42e-'],
    ['return parseFloat(x);', 'Infinity and beyond'],
    ['return parseFloat(x);', ' .e10'],
    ['return parseFloat(x);', '-0.00'],
    ['return parseFloat(x);', 9007199254740993n],
    ['return isNaN(x);', 'NaN'],
    ['return isNaN(x);', 1n],
    ['return isFinite(x);', ''],
    ['return isFinite(x);', '1e400'],
    ['return x ** 2;', -2.5],
    ['return x ** 1;', '-0'],
    ['return x ** 0;', NaN],
    ['return x ** 0;', 1n],
    ['return x ** -1;', -0],
    ['return Math.pow(x, 2);', '-2'],
    ['return Math.pow(x, 2, 1n / 0n);', 1n],
    ['return Math.sqrt(x);', Number.MIN_VALUE],
    ['return Math.sqrt(x);', '2'],
    ['return Math.sqrt(x);', -0],
    ['return Math.sqrt(x);', -1],
    ['return Math.fround(x);', 0.1],
    ['return Math.fround(x);', -1e-46],
    ['return Math.fround(x);', 1n],
    ['return BigInt.asIntN(8, x);', '255'],
    ['return BigInt.asIntN(8, x);', -129n],
    ['return BigInt.asIntN(0, x);', -1n],
    ['return BigInt.asUintN(64, x);', -1n],
    ['return BigInt.asUintN(16, x);', true],
    ['return BigInt.asUintN(16, x);', 42],
    ['return BigInt.asUintN(16, x);', 'wrong'],
    ['return BigInt.asIntN(32, x, 1n / 0n);', 1],
  ]);
});

test('Math.f16round covers ties, subnormal spacing and overflow with no host half required', t => {
  const rows = [
    [1 + 2 ** -11, 1], [1 + 3 * 2 ** -11, 1 + 2 ** -9],
    [-(2 ** -25), -0], [3 * 2 ** -25, 2 ** -23], [65519, 65504], [-65520, -Infinity],
    [NaN, NaN], [Infinity, Infinity],
  ];
  let code = translate('export function half(x) { return Math.f16round(x); }') + observer;
  for (const [x, y] of rows) {
    if (typeof Math.f16round === 'function') assert.ok(Object.is(Math.f16round(x), y));
    code += 'example : result (Generated.half [' + value(x) + ']) 20 = some ' +
      returned(y) + ' := by decide +kernel\n';
  }
  verify(t, code);
});

test('defaults create a temporal dead zone and evaluate exactly once in parameter order', async t => {
  const source = `
    export function add(a = 2n, b = a + 1n) { return a + b; }
    export const guard = (v = 1n / 0n) => v;
    export function before(a = b, b) { return a; }
    export function self(v = v) { return v; }
    export function update(a, b = a++, c = ++a) { return a + ":" + b + ":" + c; }
    export function unshadowed(x = NaN) { var NaN = 0; return x; }
    export function scoped(x = add()) { let add = 1n; return x + add; }
    export function nested(x) { return add(x); }
    export function guarded(x) { try { return guard(x); } catch { return 17n; } }
    export function internal() { return before(undefined, 3); }
    export function early(a = b, b = 1n / 0n) { return a; }
    export function redefine(a = 9) { var a; return ++a; }
  `;
  await checkFunctions(t, source, [
    ['add', []], ['add', [3n]], ['add', [1n, 10n]], ['add', [undefined, 10n]],
    ['guard', []], ['guard', [null]], ['guard', [false]], ['guard', [0]],
    ['before', [undefined, 3]], ['before', [7]], ['self', []], ['self', [7n]],
    ['update', [3]], ['update', [4, 0]], ['unshadowed', []], ['scoped', []],
    ['nested', [2n]], ['nested', [undefined]], ['guarded', []], ['guarded', [null]],
    ['internal', []], ['early', []], ['redefine', []],
  ]);
});

test('literal module constants, shadowing, aliases and default export order', async t => {
  const source = `
    const floor = -5n, price = 7n, tag = "🚀", flag = true;
    export const zero = -0;
    export { floor as minimum };
    const adjust = (x = price) => x < floor ? floor : x + price;
    export function cost(x) { return adjust(x); }
    export function text(x) { return flag ? tag + x : ""; }
    export function shadow(price) { return price + floor; }
    export function early() { return floor; let floor; }
    export default adjust;
  `;
  await checkFunctions(t, source, [
    ['cost', []], ['cost', [-100n]], ['cost', [3n]], ['default', [0n]],
    ['text', [42n]], ['shadow', [0n]], ['early', []],
  ]);
  verify(t, translate(source) + `
example : Generated.minimum = .bigint (-5) := rfl
example : Generated.zero = .number (.ofBits 0x8000000000000000) := rfl
`);
  await checkFunctions(t, 'export default f; function f(n) { return n + 1; }', [['default', [8]]]);
  verify(t, translate('const $v = true; export default $v;') +
    'example : Generated.«default» = .bool true := rfl\n');
});

test('standalone function declarations become internal Lean entry points', t => {
  const code = translate('const c = 4n; function twice(x) { return x + x; } const f = () => twice(c);');
  assert.match(code, /Internal verification entry points/);
  verify(t, code + observer + `
example : result (Generated.f []) 60 = some (.returned (.bigint 8)) := by decide +kernel
example : result (Generated.twice [.bigint 3]) 60 = some (.returned (.bigint 6)) := by decide +kernel
`);
});

test('closed module links preserve default imports, constants, re-exports and cyclic calls', async t => {
  const root = 'examples/javascript/modules/';
  const invoice = await import('../examples/javascript/modules/main.js');
  const parity = await import('../examples/javascript/modules/even.js');
  let code = translate(readFileSync(root + 'main.js', 'utf8'), [
    '--module', 'lib/api.js=' + root + 'lib/api.js', '--module', 'rates.js=' + root + 'rates.js',
  ]);
  // The cycle needs its real entry ID. Compile that trusted fixture from disk.
  const cycle = spawnSync(cli, ['--namespace', 'Parity', root + 'even.js',
    '--module', 'odd.js=' + root + 'odd.js'], { encoding: 'utf8', timeout: 60_000 });
  assert.ifError(cycle.error);
  assert.equal(cycle.status, 0, cycle.stderr);
  code += cycle.stdout.replace('import Leaner.Source.Local\n', '') + observer;
  code += 'example : Generated.base = ' + value(invoice.base) + ' := by decide +kernel\n';
  for (const [q, price] of [[4n, 7n], [0n, 12n], [8n, -1000000000000000000000n]]) {
    code += 'example : result (Generated.invoice [' + [q, price].map(value) +
      ']) 100 = some ' + returned(invoice.invoice(q, price)) + ' := by decide +kernel\n';
  }
  for (const n of [0, 1, 4, 7]) {
    for (const key of ['even', 'odd']) {
      code += 'example : result (Parity.' + key + ' [' + value(n) + ']) 600 = some ' +
        returned(parity[key](n)) + ' := by decide +kernel\n';
    }
  }
  verify(t, code);
});

test('decimal formatting preserves ties, carry, exceptional values and argument evaluation', async t => {
  await checkBodies(t, [
    ['return x.toFixed();', -0],
    ['return x.toFixed(2);', 1.005],
    ['return x.toFixed(1);', -1.25],
    ['return x.toFixed(0);', 1000000000000000128],
    ['return x.toFixed(2);', 1e21],
    ['return x.toExponential();', Number.MIN_VALUE],
    ['return x.toExponential(2);', 99.99],
    ['return x.toPrecision(3);', 0.000001234],
    ['return x.toPrecision(2);', -0.0000001234],
    ['return x.toPrecision("4");', 1],
    ['return x.toPrecision(undefined);', Number.MAX_VALUE],
    ['return x.toPrecision(0);', 9],
    ['return x.toPrecision(0);', Infinity],
    ['return x.toExponential(101);', NaN],
    ['return x.toFixed(101);', Infinity],
    ['return x.toFixed(1n);', 1],
    ['return x.toFixed(1n, 1n / 0n);', 1],
    ['return x.toPrecision(1n / 0n);', null],
    ['return x.toFixed(3);', 2n],
    ['return x.toFixed(2, x++) + x;', 3.5],
  ]);
});

test('replacement substitutions, padding and repetition use UTF-16 units', async t => {
  await checkBodies(t, [
    ['return x.replace("aa", "b");', 'aaaa'],
    ['return x.replaceAll("aa", "b");', 'aaaaa'],
    ['return x.replaceAll("", ".");', '🚀a'],
    ['return x.replaceAll("x", "$&-$$-$1-$<abc>");', 'xax'],
    ['return x.replace("b", "$`/$&/$\\\'");', 'abc'],
    ['return x.replaceAll(2n, false);', '122'],
    ['return x.replace("a");', 'abc'],
    ['return x.replace(null, 1n / 0n);', null],
    ['return x.padStart(7, "ab");', 'xy'],
    ['return x.padEnd(2, "🚀");', 'a'],
    ['return x.padEnd(99, "");', 'x'],
    ['return x.padStart(3);', 'x'],
    ['return x.repeat();', '🚀'],
    ['return x.repeat(3);', 'abc'],
    ['return x.repeat(-1);', ''],
    ['return x.repeat(2, x = "z") + x;', 'abc'],
    ['return x.repeat(0, 1n / 0n);', true],
  ]);
});

test('optional chains stop at the chain boundary and skip effects on absent values', async t => {
  await checkBodies(t, [
    ['return x?.length ?? 42;', null],
    ['return x?.length;', '🚀'],
    ['return x?.trim().length;', undefined],
    ['return x?.trim().length;', '  Hello  '],
    ['return (x?.trim()).length;', null],
    ['return x?.[0]?.length;', ''],
    ['return x?.[0].length;', ''],
    ['let n = 0; x?.[n++]; return n;', null],
    ['let n = 0; x?.[n++]; return n;', 'yes'],
    ['let n = 1; x?.slice(++n); return n;', null],
    ['let n = 1; x?.slice(++n); return n;', 'abc'],
    ['return x?.at(0)?.trim().length;', ' a'],
    ['return x.trim?.(1n / 0n);', 2],
    ['return x.trim?.(1n / 0n);', null],
    ['return x?.trim?.(1n / 0n).length;', null],
    ['return x?.trim?.(1n / 0n).length;', false],
    ['return x?.trim?.(1n / 0n).length;', 'a'],
    ['return x?.toFixed?.(1);', 4],
    ['return x?.toFixed?.(1);', '4'],
    ['return x?.valueOf?.();', 0],
    ['return x?.toString().trim();', -0],
    ['return Math?.abs?.(x);', -4],
    ['const a = [x]; return a?.at(0)?.trim();', ' yay'],
    ['return a?.length; const a = [];'],
    ['const a = {x}; return a?.x?.length;', 'xy'],
    ['let n = 0; (n++, x)?.[n++]; return n;', null],
  ]);
  await checkFunctions(t, 'function get(x){return x;} export const f = x => get?.(x)?.length;',
    [['f', [null]], ['f', ['a']]]);
});

test('primitive toString coerces radices after all arguments and uses shortest round-trip digits', async t => {
  await checkBodies(t, [
    ['return x.toString(2);', -13.75],
    ['return x.toString(16);', 0.1],
    ['return x.toString("16");', -0],
    ['return x.toString(32.5);', 31.5],
    ['return x.toString(16);', 0x123456789abcdef0123456789abcdefn],
    ['return x.toString(36);', -1295n],
    ['return x.toString(3);', 111111111111111111111111111111n],
    ['return x.toString(1);', Infinity],
    ['return x.toString(37);', 1n],
    ['return x.toString(10n);', 2],
    ['return x.toString(undefined);', 2],
    ['return x.toString(2n);', 'ignored'],
    ['return x.toString(0);', false],
    ['return x.toString(0, 1n / 0n);', 1],
    ['return x?.toString?.(16);', 15],
  ]);
  // Node 22.16 produces a different value here. Check the recommended
  // ECMA-262 nearest spelling, including the last base-12 digit.
  const code = translate('export const digits = () => (0.1).toString(12);') + observer;
  verify(t, code + 'example : result (Generated.digits []) 20 = some ' +
    returned('0.124972497249724b') + ' := by decide +kernel\n');
});

test('binding patterns preserve initialization order, holes, TDZ and Unicode iteration', async t => {
  await checkBodies(t, [
    ['const [a,,b] = [x++,x++,x++]; return a*10+b;', 3],
    ['let [a=3,b=a+1] = []; return ++b;'],
    ['const [a=b,b=1] = []; return a;'],
    ['const [a=a] = [x]; return a;', 0],
    ['const [a=a] = [x]; return a;', undefined],
    ['const [a=1n/0n] = [x]; return a;', null],
    ['const [a=1n/0n] = [x]; return a;', undefined],
    ['const [a] = [1, 1n/0n]; return a;'],
    ['const pair = [undefined,3]; const [a = pair[1]++, b] = pair; return a + b;'],
    ['const [a,,b,c=4] = x; return a+b+c;', '🚀!A'],
    ['const [a,,b,c=4] = x; return a+b+c;', 'a'],
    ['const [a] = x; return a;', '\ud800b'],
    ['const [] = x; return 2;', 1],
    ['let [a,b] = x; return a;', null],
    ['var [a,b=a] = [1]; return b;'],
    ['var [a=b,b=1] = []; return a;'],
    ['return a; if (x) { var [a] = [x]; }', true],
    ['let { cost: a = x, missing: b = a } = {cost: undefined}; return ++b;', 4n],
    ['const obj={x, y:2}; const {x:a=obj.y++, y} = obj; return a+y;', undefined],
    ['const obj={x, y:2}; const {x:a=obj.y++, y} = obj; return a+y;', 10],
    ['const {x: a, x: b} = {x:1, x:2}; return a+b;'],
    ['const {length: n, 0: first} = x; return n + first;', '🚀'],
    ['const {length, 1: second} = [4, 5]; return length * second;'],
    ['const {length=2} = x; return length;', 1],
    ['const {} = x; return true;', null],
    ['let y=0; for (let [i,n]=[0,3]; i<n; ++i) y+=i; return y;'],
    ['switch (x) { case 1: const [a,b=a]=[7]; default: return b; }', 1],
    ['switch (x) { case 1: const [a,b=a]=[7]; default: return b; }', 2],
    ['const [a] = a; return a;'],
    ['const {length: a} = a; return a;'],
  ]);
});

test('URI operations preserve reserved escapes, multibyte characters and URIError', async t => {
  await checkBodies(t, [
    ['return encodeURI(x);', 'https://a/b:c?x=🦊&y=# a%'],
    ['return encodeURIComponent(x);', '☃/+?:#'],
    ['return decodeURI(x);', '%2f%3f%23%2B%3A%41'],
    ['return decodeURIComponent(x);', '%2f%3f%23%2B%3A%41'],
    ['return decodeURI(x);', '%F0%9F%9A%80'],
    ['return decodeURIComponent(x);', '\ud800%00'],
    ['return decodeURIComponent(x);', '%C0%80'],
    ['return decodeURI(x);', '%ED%A0%80'],
    ['return decodeURI(x);', '%F4%90%80%80'],
    ['return decodeURI(x);', 'broken%9'],
    ['return encodeURIComponent(x);', '\ud800'],
    ['return encodeURI(x);', '\udc00'],
    ['return encodeURI(x, 1n / 0n);', '\ud800'],
    ['return encodeURI();'],
    ['return decodeURIComponent(x);', 123n],
    ['return decodeURI(encodeURI(x));', '🚀;/# \u0000'],
    ['return decodeURIComponent(encodeURIComponent(x));', '🚀;/# \u0000'],
    ['try {return decodeURIComponent(x);} catch {return null;}', '%E0%80'],
  ]);
});

test('array searches, joins and own properties observe the evaluated arguments', async t => {
  await checkBodies(t, [
    ['return [NaN, x].includes(NaN);', 1],
    ['return [NaN, x].indexOf(NaN);', 1],
    ['return [undefined, x].includes();', false],
    ['return [x, -0, false].indexOf(+0, -2.99);', 0],
    ['return [x, 5n, x].lastIndexOf(x);', 4n],
    ['return [x, 5n, x].lastIndexOf(x, undefined);', 4n],
    ['return [x, 5n, x].lastIndexOf(x, -Infinity);', 4n],
    ['return [x, x, x].lastIndexOf(x, -1.9);', '\uD800'],
    ['return [2, 3].indexOf(2, 0n);'],
    ['return [].indexOf(2, 0n);'],
    ['return [].lastIndexOf(2, 0n);'],
    ['return [].includes(2, 0n);'],
    ['return [1, 2].includes(2, 0n, 1n / 0n);'],
    ['const a=[1,2]; return a.indexOf(a[0], a[0]=0, a[1]=1);'],
    ['const a=[1,2]; return a.at(-1,a[1]=9);'],
    ['const a=[null, undefined, x, -0, NaN]; return a.join("|");', 7n],
    ['const a=[x,2]; return a.toString(a[0]=4);', 0],
    ['const a=[1,2]; return a.join(null,a[0]=3);'],
    ['return Array.isArray([x]);', undefined],
    ['return Array.isArray({x});', true],
    ['return Array?.isArray?.([x]);', null],
    ['return [x,2]?.includes?.(x);', NaN],
    ['return Array.isArray(1n / 0n);'],
    ['return Array.isArray(x,x++) || x;', 5],
    ['return Array.isArray(a,1n/0n); const a=[];'],
    ['return Object.hasOwn([undefined], -0);'],
    ['return Object.hasOwn([], "length");'],
    ['return Object.hasOwn([x], "includes");'],
    ['const a = { x, undefined: 1 }; return Object.hasOwn(a);'],
    ['return Object.hasOwn({toString:undefined},x);', 'toString'],
    ['return Object.hasOwn({}, x);', 'constructor'],
    ['return Object.hasOwn("💡", x);', 1],
    ['return Object.hasOwn("💡", x);', -0],
    ['return Object.hasOwn("💡", x);', '-0'],
    ['return Object.hasOwn("💡", x);', '01'],
    ['return Object.hasOwn("💡", x);', 2],
    ['return Object.hasOwn("", "length");'],
    ['return Object.hasOwn(null, 1n / 0n);'],
    ['return Object.hasOwn(undefined);'],
    ['return Object.hasOwn(5n,"toString");'],
  ]);
});

test('flat JSON serialization orders keys, resolves duplicates and handles lone surrogates', async t => {
  await checkBodies(t, [
    ['return JSON.stringify();'],
    ['return JSON.stringify(x);', undefined],
    ['return JSON.stringify(x);', '\ud800\n\u0000\ud83d\ude00\udc00'],
    ['return JSON.stringify(x);', -0],
    ['return JSON?.stringify?.(x);', 15],
    ['return JSON.stringify(x);', 1n],
    ['const a=[x,undefined,NaN,Infinity,false,""]; return JSON.stringify(a);', null],
    ['return JSON.stringify([x,1n / 0n]);', 1n],
    ['const a = {z: 1n, q:x, z:2, a:undefined}; return JSON.stringify(a);', -Infinity],
    ['return JSON.stringify({b:x++,2:x++,a:x++,1:x++,b:x++});', 3],
    ['return JSON.stringify({"4294967295":1,"01":2,"4294967294":3,0:4,"":5,"1":6});'],
    ['const a={"\\ud800":x}; a["\\ud800"]++; return JSON.stringify(a);', 40],
    ['const a={toJSON:42, x}; return JSON.stringify(a);', 'hello'],
    ['return JSON.stringify({x, y:undefined});', 2n],
    ['return JSON.stringify(a); const a = {};'],
  ]);
});

test('typed arrays separate the expression result from converted storage', async t => {
  await checkBodies(t, [
    ['const a=new Uint8Array([x]); return ++a[0] + ":" + a[0];', 255],
    ['const a=new Uint8Array([x]); return a[0]++ + ":" + a[0];', 255],
    ['const a=new Int8Array([x]); return (a[0] += 2) + ":" + a[0];', 127],
    ['const a=new Uint16Array(2); return (a["1"]=x) + ":" + a.join();', -1],
    ['const a=new Int16Array(1); return (a[0] ||= x) + ":" + a[0];', 32768],
    ['const a=new Int32Array([1]); return (a[0] &&= x) + ":" + a[0];', '2147483648'],
    ['const a=new Uint32Array([x]); return a[0] ??= 1n/0n;', -1],
    ['const a=new Uint8ClampedArray([x,2.5,3.5,-1,Infinity]); return a.join();', NaN],
    ['const a=new Float32Array([x]); return a.at(-1);', 1.1],
    ['const a=new Float64Array([x]); return Object.is(a[0],-0);', -0],
    ['const a=new Float32Array([NaN]); return a.includes(x);', NaN],
    ['const a=new BigUint64Array([x]); return a[0];', -1n],
    ['const a=new BigInt64Array(2); return (a[0]=x) + ":" + a.join();', 2n ** 63n],
    ['const a=new BigUint64Array([x]); return a[0];', '1x'],
    ['const a=new BigUint64Array([x]); return a[0];', true],
    ['const a=new BigInt64Array([1]); return a[0];'],
    ['const a=new Uint8Array([1n,1n/0n]); return a[0];'],
    ['const a=new Uint8Array(1); return a[4]=x;', 1n],
    ['const a=new Uint8Array(0); return a[0]=x;', 7],
    ['const a=new Uint8Array(1); a[-1]=x; return a[0];', 42],
    ['const a=new Uint8Array(1); a[0.5]=x; return a[0];', 42],
    ['const a=new Uint8Array(2); let i=0; a[i++] += i; return a.join();'],
    ['const a=new Uint8Array(3); for(let i=0;i<a.length;i++) a[i]=300+i; return a.join();'],
    ['const a=new Uint8Array([1,2]); a[0] += (a[0]=9); return a[0];'],
    ['const a=new Uint8Array([1]); return a[5]++;'],
    ['const a=new BigInt64Array(); return a[5]++;'],
    ['const a=new Uint32Array([x,2]); return JSON.stringify(a);', -1],
    ['const a=new BigUint64Array([x]); return JSON.stringify(a);', 1n],
    ['const a=new Uint8Array([x]); return Array.isArray(a);', 5],
    ['const a=new Uint8Array([x]); return ArrayBuffer.isView(a);', 5],
    ['return ArrayBuffer.isView([1]);'],
    ['const a=new Uint16Array(3); return a.byteOffset+a.byteLength+a.BYTES_PER_ELEMENT+Uint16Array.BYTES_PER_ELEMENT;'],
    ['return Object.hasOwn(new Int8Array(0),"length");'],
    ['return new Uint8Array([x]).at(-1);', 299],
    ['return new Int32Array([x])[0];', 2 ** 31],
    ['let total=0; for (const v of new Uint8Array([x,4])) total+=v; return total;', -1],
    ['const [p,q]=new BigInt64Array([x,3n]); return p+q;', '7'],
    ['return a[0]=1n/0n; const a=new Int32Array(1);'],
    ['const a=new Int8Array([a[0]]); return a[0];'],
    ['switch(x){case 1:const a=new Int8Array([128]); a[0]++; return a[0];}', 1],
  ]);
  // Node 22 requires a flag for Float16Array. Check the ties-to-even result
  // and signed zero directly, even on a reference engine without it.
  verify(t, translate('export function f(x){return new Float16Array([x])[0];}') + observer +
    'example : result (Generated.f [' + value(1 + 2 ** -11) + ']) 50 = some ' + returned(1) +
    ' := by decide +kernel\nexample : result (Generated.f [' + value(-0) + ']) 50 = some ' +
    returned(-0) + ' := by decide +kernel\n');
});

test('default Unicode casing preserves UTF-16 and observes the context of Greek sigma', async t => {
  await checkBodies(t, [
    ['return x.toLowerCase();', 'ΟΔΟΣ'],
    ['return x.toLowerCase();', 'AΣ\u0301B'],
    ['return x.toLowerCase();', 'A\u0301Σ\u0301'],
    ['return x.toUpperCase();', 'Straße ﬃ'],
    ['return x.toLowerCase();', 'İIıi'],
    ['return x.toUpperCase();', '\ud800𐐨\udc00'],
    ['return x?.toUpperCase()?.toLowerCase();', 'Mix✶ß'],
    ['return x?.toLowerCase(1n/0n);', null],
    ['return x.toLowerCase?.(1n/0n);', 3],
    ['return x.toUpperCase(1n/0n);', 'z'],
    ['return x.toUpperCase(1n/0n);', null],
    ['return x.toUpperCase(x = "b") + x;', 'a'],
    ['return x.toLowerCase();', false],
  ]);
});

test('Unicode normalization composes, decomposes and checks the form after argument effects', async t => {
  await checkBodies(t, [
    ['return x.normalize();', 'e\u0301'],
    ['return x.normalize(undefined);', 'a\u0315\u0300'],
    ['return x.normalize("NFC");', '\u1100\u1161\u11a8'],
    ['return x.normalize("NFD");', 'À각'],
    ['return x.normalize("NFKC");', '\ud800ﬁ①\udc00'],
    ['return x.normalize("NFKD");', '㌀ṩ'],
    ['return x.normalize(x = "NFD") + x;', 'é'],
    ['return x.normalize("nfkc");', 'fi'],
    ['return x.normalize(null);', ''],
    ['return x.normalize("bad", 1n+1);', ''],
    ['return x.normalize(1n/0n);', null],
    ['return x.normalize(1n/0n);', false],
    ['return x.normalize?.(1n/0n);', 3],
    ['return x?.normalize("bad");', undefined],
  ]);
});

test('fresh regular expression literals use UTF-16, anchors, alternatives and repetition', async t => {
  await checkBodies(t, [
    ['return /^abc$/.test(x);', 'abc'],
    ['return /^abc$/.test(x);', 'abc\n'],
    ['return /^abc$/m.test(x);', '\rabc\u2028'],
    ['return /^.$/.test(x);', '\n'],
    ['return /^.$/s.test(x);', '\n'],
    ['return /^.$/.test(x);', '😀'],
    ['return /^..$/.test(x);', '😀'],
    ['return /^.$/u.test(x);', '😀'],
    ['return /^\\ud83d\\ude00$/u.test(x);', '😀'],
    ['return /^\\u{1f600}$/u.test(x);', '😀'],
    ['return /^\\ud800$/v.test(x);', '\ud800'],
    ['return /^[\\u{10000}-\\u{10ffff}]+$/u.test(x);', '𐐨🚀'],
    ['return /^𐐀$/iu.test(x);', '𐐨'],
    ['return /^\\w+$/iu.test(x);', 'Kſ'],
    ['return /^\\w+$/i.test(x);', 'Kſ'],
    ['return /^σ$/i.test(x);', 'ς'],
    ['return /[[a-z]&&[^aeiou]]/iv.test(x);', 'Z'],
    ['return /[[a-z]--[aeiou]]/v.test(x);', 'au'],
    ['return /a/y.test(x);', 'ba'],
    ['return /a/igy.test(x);', 'Aa'],
    ['return /^\\ud800$/.test(x);', '\ud800'],
    ['return /^\\d{2,3}-[A-Z]+$/.test(x);', '32-USD'],
    ['return /a(?:b|c){1,3}?d/.test(x);', 'abcbdf'],
    ['return /^(ab|c)*$/.test(x);', 'ababca'],
    ['return /^(?:a?|b)*$/.test(x);', 'abaa'],
    ['return /[^a-z\\d]/.test(x);', 'a9é'],
    ['return /\\bkey\\b/.test(x);', 'a_key'],
    ['return /\\bkey\\b/.test(x);', 'a-key!'],
    ['return /\\Bz\\B/.test(x);', 'azure'],
    ['return /\\s+/.test(x);', '\ufeff'],
    ['return /\\//.test(x);', '/'],
    ['return /abc/dg.test(x);', 'abc'],
    ['return /undefined/.test();'],
    ['return /42/.test(x);', 42n],
    ['return /null/.test(x);', null],
    ['return /a/.test(x, x="b") && x==="b";', 'a'],
    ['return /a/.test(x,1n/0n);', 'a'],
    ['return /a/?.test?.(x);', 'a'],
    ['let n=0; for(let i=0;i<3;i++) if(/a/g.test(x)) n++; return n;', 'a'],
  ]);
});
