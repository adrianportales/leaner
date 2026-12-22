import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { dirname, join } from 'node:path';
import { pathToFileURL } from 'node:url';
import test from 'node:test';
import { constants, runInNewContext } from 'node:vm';
import { cli, translateJavaScript, verify } from './support.mjs';

function translate(source) {
  return translateJavaScript(source, ['--heap']);
}

function scalar(x) {
  if (x === undefined) return '.undefined';
  if (x === null) return '.null';
  if (typeof x === 'bigint') return '(.bigint (' + x + '))';
  if (typeof x === 'string') {
    const units = Array.from({ length: x.length }, (_, i) => x.charCodeAt(i));
    return '(.string [' + units + '])';
  }
  if (typeof x === 'boolean') return '(.bool ' + x + ')';
  assert.equal(typeof x, 'number', 'the fixture must return a primitive');
  const bits = Buffer.alloc(8);
  bits.writeDoubleBE(x);
  return '(.number (.ofBits 0x' + bits.toString('hex') + '))';
}

// Only trusted, checked-in examples are evaluated in Node. Isolate each
// realm so edits to intrinsic objects cannot leak between cases.
function expected(source) {
  let value;
  try {
    value = runInNewContext('(()=>{"use strict";' + source + '})()', {}, { timeout: 2000 });
  } catch (error) {
    assert.match(error.name, /^(Type|Syntax|URI|Reference|Range)?Error$/);
    return '(.error "' + error.name + '")';
  }
  return '(.ok ' + scalar(value) + ')';
}

const harness = `
open Leaner.Source Leaner.Source.Heap
def checkCase (n : Nat) (s : Heap.State) (want : Except String Value) : IO Unit := do
  let got := engine.observe 2000000 s
  let ok := match got, want with
    | .returned (.prim x), .ok y => x == y
    | .threw _ (some kind), .error k => kind == k
    | _, _ => false
  if !ok then IO.println s!"case {n} returned {repr got}, expected {repr want}"
`;

function compare(name, cases) {
  test(name, t => {
    const source = cases.map((body, i) => 'export function run' + i + '(){' + body + '}\n').join('');
    const checks = cases.map((body, i) =>
      '#eval checkCase ' + i + ' (Generated.run' + i + ' []) ' + expected(body) + '\n').join('');
    const log = verify(t, translate(source) + harness + checks);
    if (log != null) assert.equal(log.trim(), '', log + '\n' + source);
  });
}

function compareAsync(name, cases) {
  test(name, async t => {
    const source = cases.map((body, i) => 'export async function run' + i + '(){' + body + '}\n').join('');
    let checks = '';
    for (const [i, body] of cases.entries()) {
      let want;
      try {
        const v = await runInNewContext('(async()=>{"use strict";' + body + '})()', {}, { timeout: 2000 });
        want = '(.ok ' + scalar(v) + ')';
      } catch (error) {
        assert.match(error.name, /^(Type|Syntax|URI|Reference|Range)?Error$/);
        want = '(.error "' + error.name + '")';
      }
      checks += '#eval checkCase ' + i + ' (awaitEntry Generated.ts_program "run' + i + '" []) ' + want + '\n';
    }
    const log = verify(t, translate(source) + harness + checks);
    if (log != null) assert.equal(log.trim(), '', log + '\n' + source);
  });
}

compare('heap closures, receivers, references and abrupt control match Node', [
  "const capture = (x) => () => ++x;const inc=capture(15n);return inc()+inc()",
  "const obj={x:10n,get value(){ this.x++; throw this.x; }}; let y=obj;try{y.value}catch(e){return obj.x+e} ",
  "function A(x){this.x=x} A.prototype.step=function(){return this.x++};const a=new A(6n);return a.step()+a.step()",
  "let a=[];for(let i=0n;i<3n;++i)a[i]=()=>i;return a[0]()+a[1]()*10n+a[2]()*100n",
  "let x=0n;outer:for(let i=0n;i<5n;i++){try{if(i<2n) continue;if(i===3n)break outer;x+=10n} finally{x++}}return x",
  "const x={a:3n, f(){return this.a;}};return (x?.f)() + (null?.f?.()??1n)",
  "const x={a:3n,b:{c:4n}};const {b:{c},a:d=9n}=x; return c+d",
  "const x={a:3n,b:4n};let y=0n;for(let i in x)y+=x[i];return y",
  "let t = \"\"; const x={valueOf(){t+=\"L\";return 1n}}, y={valueOf(){t+=\"R\";return 2n}};return x+y+t",
  "let x={}; let result=0n;switch(3n) { default:result=60n;case 3n:result+=1n;case 4n:result+=3n;break; }return result",
  "let obj={a:3n};let x=obj.a++;return obj.a*100n+x",
  "const fib=(x)=>x<2n?x:fib(x-1n)+fib(x-2n);return fib(9n)",
]);

compare('heap symbol, scalar, Date and error builtins match Node', [
  "return Number.parseInt === parseInt && Number.parseFloat === parseFloat",
  "let x=Symbol.for(\"a\"); return x===Symbol.for(\"a\") && x!==Symbol(\"a\") && x.description===\"a\" && Symbol.keyFor(x)===\"a\"",
  "let s=Symbol(\"a\"),obj={ [s]:42n }; return String(s)+obj[s]",
  "return typeof (()=>1) + typeof [] + typeof Symbol()",
  "return new Number(\"3.5\")+new String(\"wow\")",
  "return ([1n,3n][1] ?? 0n) + (undefined ?? 4n)",
  "let a=new RangeError(\"hint\",{cause:4n});return String(a)+a.cause+(a instanceof Error)",
  "try { const x=0; x++; }catch(e){return e.name + (e instanceof TypeError)}",
  "let result=\"\"; const x={ [Symbol.toPrimitive](h){result+=h;return 3} }; return +x+x+String(x)+result",
  "return Math.max(...[3,7,-0])",
  "let obj={ [Symbol.iterator]:function(){let i=0n;return {next(){return {value:i++,done:i===6n}}}}}; let s=0n;for(let x of obj)s+=x;return s",
  "let x=0n;let obj={ [Symbol.iterator](){return {next(){return{value:7n}},return(){x++;return{}}}}};for(let y of obj){x+=y;break}return x",
  "let s=\"\"; for(let x of \"A🚛Ω\")s+=x+x.length;return s",
  "let [first,,...tail]=\"abcd\";return first+tail[0]+tail[1]",
  "let x=new Date(0);x.setUTCFullYear(2004,1,29);return x.toJSON()",
  "return new Date(\"2020-02-29T01:00:00.500Z\").getUTCDate()",
  "return new Date(0).valueOf()",
  "return Number.isInteger(new Number(42))",
  "let hits=0; const x={valueOf(){hits++;throw 2}}; try{ Math.max(Symbol(),x); }catch{} return hits",
  "let a=0; const x={ toString(){a++;return \"z\"} };return \"x\".padStart(0,x)+a",
  "let a=[];let n=0; a.length={valueOf(){return ++n}};return n",
  "let a=[],n=0;try{a.length={valueOf(){return ++n}}}catch(e){return n+e.name}",
  "const x=new Boolean(false);return x.valueOf()===false && !!x",
  "return Math.hypot(3,4).toFixed(2)",
  "function f(a,b){return this.x+a+b}const g=f.bind({x:2n},4n);return g(5n)+g.name+g.length",
  "let obj={ x:7n, f(a){return this.x+a} };return obj.f.call({x:6n},3n)",
  "function f(a){return arguments.length+arguments[0]+a}return f(2,3)",
  "let f=(x,y=x)=>()=>y;return f(8)()",
  "let x=1n; function g(a=()=>x){var x=2n; return a()} return g()",
  "try{throw new Error(\"diagnostic\")}catch(e){return e.message}",
  "let x = Symbol(\"s\"); return !!x && Symbol.keyFor(x)===undefined && !(x==1)",
]);

compare('heap array mutation, iteration and destructuring match Node', [
  "return [1,2,3].map(x=>x*2).filter(x=>x>3).reduce((a,x)=>a+x,0)",
  "let a=[1,,3];a[4]=8;return JSON.stringify([a.length,2 in a,1 in a,[...a].includes(undefined),a.map(x=>x*3)])",
  "let a=[];let f=[];for(let i=0;i<3;i++)f.push(()=>i);return f.map(fn=>fn()).join(\"\")",
  "let a=[3,-1,4,2];let alias=a;alias.sort((a,b)=>a-b);return a.join(\"/\")",
  "let order=[];let a=[1,2,3];let b=a.map((x,i)=>{order.push(i);delete a[2];a.push(10);return x+1});return JSON.stringify([a,b,order])",
  "const s=\"a🚀z\";return Array.from(s,x=>x.length).join(\"\")",
  "let x=[1,2,3];const it=x.values();let a=it.next().value;x[1]=10;return a+it.next().value",
  "let x=[1,2,3],y=x.splice(1,1,5,6);return JSON.stringify([x,y])",
  "let a=[];a.push(a);return \"x\"+a.join()+\"y\"",
  "let a=Array(4);a[2]=3;return a.includes(undefined)&&!a.some(x=>x===undefined)&&a.indexOf(undefined)===-1",
  "let [a,b=4,...rest]=[1,undefined,2,3];return b+rest.reduce((m,x)=>m*x,a)",
  "let n=0n;const it={next(){n++;return{get value(){n+=100n;return 3}}},[Symbol.iterator](){return this}};let [,a]=it;return n",
  "let a=[1,2,3];return JSON.stringify([a.toReversed(),a.with(-1,9),a.toSpliced(1,2),a.toSorted()])",
  "return JSON.stringify([1,[,3,[4]]].flat(Infinity))",
  "let x={length:2,1:\"x\"};let s=Array.prototype.join.call(x,\"+\"); Array.prototype.unshift.call(x,\"a\");return s+JSON.stringify(x)",
  "let a=[1,2,3];let {length:l,[1]:x,...remain}=a;return JSON.stringify([l,x,remain])",
  "let a=[1,2]; Object.defineProperty(a,\"1\",{configurable:false});try{a.length=0}catch(e){return e.name+a.length}",
  "let p=Object.create(Array.prototype);p[1]=42;let a=Array(3);Object.setPrototypeOf(a,p);return a.map(x=>x+1).join()",
  "let a=[1,2];let results=[];a.forEach((x,i)=>{if(i===0)a.push(3);results.push(x)});return results.join()",
  "let a=[1,2];let x=0;for(let [i,n] of a.entries()){x+=n;if(!i)a.push(3)}return x",
  "let log=[],x={ [Symbol.iterator](){return {next(){return {value:7}},return(){log.push(\"close\");return {}}}}};for(let v of x){try{break}finally{log.push(\"finally\")}}return log.join()",
  "let lst=[];for(let i=0;i<3;i++){try{if(i===1)continue;lst.push(i)}finally{lst.push(9)}}return lst.join()",
  "let a=[3n,2n];try{a.sort((x,y)=>x-y)}catch(e){return e.name}",
  "let a=[1,2,3];let C=function(n){this.n=n};a.constructor={[Symbol.species]:C};let b=a.map(x=>2*x);return JSON.stringify(b)",
  "return Array.isArray(Array.prototype)&&([] instanceof Array)&&Array.prototype.values===Array.prototype[Symbol.iterator]",
  "function f(){return Array.from(arguments).join()} return f(1,2,3)",
  "let f=(a=1,b=()=>a)=>{var a=2;return b()};return f()",
  "let [a,b]=[7,2];[a,b]=[b,a];return 10*a+b",
  "let a=0;const target={};({x:target[++a],...target.rest}={x:2,y:3});return JSON.stringify(target)",
]);

compare('heap locale methods capture the date before reading locales and respect the hour cycle', [
  "const d=new Date(0);const locales={0:'en-US',get length(){d.setTime(NaN);return 1}};return d.toLocaleDateString(locales,{timeZone:'UTC'})+':'+d.getTime()",
  "return new Date(0).toLocaleTimeString('en-US-u-hc-h23',{timeZone:'UTC'})",
]);

compare('heap JSON traversal, descriptors and reflection match Node', [
  "return JSON.stringify(JSON.parse('{\"a\":1,\"__proto__\":4,\"a\":2,\"01\":false,\"2\":true}'))",
  "let x={};x.self=x;return JSON.stringify(x)",
  "let x={a:1};return JSON.stringify([x,x])",
  "return JSON.stringify({a:undefined,b:NaN,c:Symbol(),d:[()=>1,Infinity,,null]})",
  "let x={x:3};return JSON.stringify(x,function(k,v){return k==\"x\"?v*2:v})",
  "let x={a:3,b:{1:\"a\",2:\"b\"},1:\"A\",2:\"B\"};return JSON.stringify(x,[\"2\",\"1\",\"2\",\"b\"],2)",
  "let s=\"\";let x=JSON.parse('{\"b\":[1,2],\"a\":3}',function(k,v){s+=k;return k==\"0\"?undefined:v});return JSON.stringify(x)+s",
  "let s=\"\";let x={get a(){s+=\"a\";delete this.b;return 1},b:2};return JSON.stringify(x)+s",
  "let x=JSON.parse('{\"__proto__\":{\"p\":2}}');return x.p===undefined && x.__proto__.p===2",
  "return JSON.stringify(new Date(0))",
  "return JSON.stringify({a:1n})",
  "BigInt.prototype.toJSON=function(k){return this.toString()+k};return JSON.stringify({x:32n})",
  "return JSON.stringify([new Boolean(false), new Number(3),new String(\"x\")])",
  "return JSON.stringify({a:7,b:null},[\"b\",new String(\"a\")],new Number(2))",
  "let a=0;let x={a:1n,get b(){a++;return 2}};try{JSON.stringify(x)}catch{}return a",
  "let a=0;let x={a:{toJSON(k){a++;return k}},b:null};return JSON.stringify(x)+a",
  "let obj={a:2};Object.defineProperty(obj,\"z\",{get(){return this.a+2},enumerable:true});return JSON.stringify({...obj,a:4})",
  "let a={x:2,y:3};const {x,...b}=a;return JSON.stringify(b)",
  "let a={x:2};let b=Object.create(a);b.y=3;let t=\"\";for(let i in b)t+=i;return t",
  "let f=()=>4;return JSON.stringify(Reflect.ownKeys(f))",
  "let a={x:2};return Object.freeze(a)===a&&Object.isFrozen(a)&&!Reflect.set(a,'x',7)",
  "let obj={foo:7};return Reflect.get({get x(){return this.foo}},\"x\",obj)",
  "let a={};Object.defineProperty(a,\"x\",{value:3,writable:false});try{a.x=4}catch(e){return e.name+a.x}",
  "let s=Symbol(\"s\");let a={get [s](){return this.x},x:6};let b=Object.assign({},a);return b[s]",
  "return JSON.stringify([Object.is(-0,+0),Object.is(NaN,NaN),Object.is({},{}), \"ab\".length])",
  "let x={get a(){return 3},set a(y){this.z=y}};x.a=9;return x.a+x.z",
  "return JSON.parse('\"\\\\uD800\"').charCodeAt(0)",
  "try {JSON.parse('{\"a\":1,}')}catch(e){return e instanceof SyntaxError}",
]);

test('heap observation separates throws, blocked execution, absence of time and budget exhaustion', t => {
  const program = translate(`
    export function clock() { return Date.now() + Math.random(); }
    export function loop() { while (true) {} }
    export function dynamic(x) { try { return eval(x); } catch { return false; } }
    export function unknown(x) { try { return Function(x)(); } catch { return false; } }
    export function thrown() { throw 7n; }
    export function caught() { try { null.x; } catch (e) { return e instanceof TypeError; } }
    export function date() {
      const d = new Date(0);
      d.setUTCMonth({ valueOf() { d.setUTCFullYear(2010); return 2; } });
      return d.getUTCFullYear();
    }
    export function invalid() {
      const d = new Date(NaN);
      d.setUTCMonth({ valueOf() { d.setTime(13); return 2; } });
      return d.getTime();
    }
  `);
  verify(t, program + `
open Leaner.Source.Heap
#guard observe 2000 (Generated.clock []) == .blocked "missing clock sample"
#guard observe 2000 (entryWith { clock := [100], random := [.zero] } Generated.ts_program "clock" []) == .returned (.nat 100)
#guard observe 2000 (Generated.loop []) == .exhausted
#guard observe 2000 (Generated.dynamic [.string [49]]) == .blocked "dynamic eval"
#guard observe 2000 (Generated.dynamic [.bigint 2]) == .returned (.prim (.bigint 2))
#guard observe 4000 (Generated.unknown [.string [49]]) == .blocked "dynamic function source outside compiled inventory"
#guard observe 2000 (Generated.thrown []) == .threw (.prim (.bigint 7)) none
#guard observe 2000 (Generated.caught []) == .returned (.bool true)
-- ECMA-262 2025 §21.4.4.33 snapshots the time before coercing month.
#guard observe 2000 (Generated.date []) == .returned (.nat 1970)
#guard observe 2000 (Generated.invalid []) == .returned (.nat 13)
`);
});

test('heap exports retain references and writes across separate calls and exceptional returns', t => {
  const program = translate(`
    const box = { count: 0n };
    export const get = () => box;
    export function add(x) { x.count += 7n; throw x; }
    export function read() { return box.count; }
  `);
  verify(t, program + `
open Leaner.Source.Heap
def repeated : Bool := Id.run do
  let ([first], .done) := run 2000 (Generated.get []) | return false
  let .returned box := first.result | return false
  let ([second], .done) := run 2000 (resumeCall Generated.ts_program first.world "add" [box])
    | return false
  if second.result != .threw box then return false
  let last := resumeCall Generated.ts_program second.world "read" []
  return observe 2000 last == .returned (.prim (.bigint 7))
#guard repeated
#guard observe 2000 (Generated.read []) == .returned (.prim (.bigint 0))
`);
});

compare('heap collection identity, weak keys and live cursors match Node', [
  "let a={},b={};let m=new Map([[a,2],[b,3],[a,7]]);return m.get(a)+m.size*10+m.get(b)",
  "const s=new Set([NaN,NaN,-0,0,1,1n,Symbol.for(\"y\"),Symbol.for(\"y\")]);return s.size",
  "const m=new Map([[1,\"a\"],[2,\"b\"]]);const it=m.keys();let a=it.next().value;m.delete(2);m.set(3,\"x\");return a+it.next().value",
  "let s=new Set([1,2]);let visited=[];s.forEach(x=>{visited.push(x);if(x===1){s.delete(2);s.add(3)}});return visited.join()",
  "let s=new Set([1,2]);let visited=[];for(const x of s){visited.push(x);if(x===1){s.clear();s.add(4)}}return visited.join()",
  "let s=new Set([1]);let it=s.values();it.next();it.next();s.add(2);return it.next().done",
  "let s=new Set([1,2,3]);let t=new Set([3,2]);return [...s.intersection(t)].join()",
  "const m=Map.groupBy([1,2,3,4,5],v=>v%2);return JSON.stringify([...m])",
  "const m=Object.groupBy([\"ab\",\"c\",\"d\"],x=>x.length);return JSON.stringify(m)",
  "let w=new WeakMap();let obj={},sym=Symbol();w.set(obj,3);w.set(sym,7);return w.get(sym)+w.get(obj)",
  "let w=new WeakSet();w.add(Symbol.for(\"a\"))",
  "let o={},m=new Map();m.set(o,m);return m.get(o)===m && !m.has({})",
  "const a=new Set([0,1]);const b=new Map([[1,9],[2,9]]);return [...a.symmetricDifference(b)].join()",
  "let a=new Set([1,2,3]);return a.isSupersetOf(new Set([1,3])) && !a.isDisjointFrom(new Set([2]))",
  "let m=new Map([[1,5],[2,6]]);let s=0;m.forEach((v,k)=>{s+=v;if(k===1)m.set(2,10)});return s",
  "let a=new Set([1,2]);let b={size:1,has:x=>false,keys:()=>[2,3].values()};return JSON.stringify([...a.union(b)])",
  "let closed=0;const source={ [Symbol.iterator](){return { next:()=>({value:1}),return(){closed++;return {}}}}};try{new Map(source)}catch{}return closed",
  "return Set.prototype.keys===Set.prototype.values && Map.prototype.entries === Map.prototype[Symbol.iterator]",
  "return Object.prototype.toString.call(new Map().keys())",
  "let s=Symbol(\"k\");return new WeakMap([[s,9]]).get(s)",
]);

compare('heap regular expressions, Unicode captures, lastIndex and symbol hooks match Node', [
  "const m=/(?<letter>[a-z]+)-(\\d+)/di.exec(\"01Foo-42!\");return JSON.stringify([m.index,m.groups,m.indices,m.indices.groups,m.input])",
  "const re=/🌺|a/gu;let m=re.exec(\"🌺a\"),n=re.exec(\"🌺a\");return JSON.stringify([m.index,n.index,re.lastIndex,re.test(\"🌺a\"),re.lastIndex])",
  "const f=()=>/x/g;let r=f();r.lastIndex=7;return r!==f()&&f().lastIndex===0",
  "const a=/abc/g;return RegExp(a)===a && new RegExp(a)!==a",
  "let RegExp=null;return /abc/g.test(\"xxabc\")",
  "const r=new RegExp(\"a/b\",\"ysig\");return r.source+\" \"+r.flags+\" \"+r.toString()",
  "return /(?<=\\bfoo)(bar)\\1(?=!)/i.exec(\"FooBarbar!\")[0]",
  "return /[\\p{Letter}&&\\p{ASCII}]+/v.exec(\"øßCity\")[0]",
  "return /^(?<part>.)-\\k<part>$/u.test(\"🙃-🙃\")",
  "const r=/a/y;r.lastIndex=1;return r.test(\"abaaa\")||r.lastIndex",
  "return new RegExp(\"x\",\"uu\")",
  "return new RegExp(\"[a-\")",
  "let r=/x/g;Object.freeze(r);return r.exec(\"x\")",
  "let r=/a/;r.exec=s=>({x:1});return r.test(\"z\")",
  "return RegExp.prototype.exec.call({}, \"input\")",
  "return JSON.stringify([...\"abcaba\"].map(s=>/a/.test(s)))",
  "return [.../(a)|b/g[Symbol.matchAll](\"abac\")].map(m=>m[1]??\"X\").join()",
  "return /(?<x>\\w+)/g[Symbol.replace](\"one TWO\",\"[$<x>]\")",
  "return JSON.stringify(/(\\d)/[Symbol.split](\"a1b2c\"))",
  "let r=/q/g;r.lastIndex=7;return r[Symbol.search](\"qa\")+\":\"+r.lastIndex",
  "let r=/x/;return r[Symbol.match](\"x\")[0]+(r instanceof RegExp)+Object.prototype.toString.call(r)",
  "let r=/(?:)/u;return r.source+new RegExp(\"\").source",
]);

compare('heap classes, names, private brands and static initialization match Node', [
  "class A{a=1;b=this.a+2;constructor(x=5){this.a=x}f(){return this.a+this.b}}return new A().f()",
  "class A{#x=4;get x(){return this.#x}set x(y){this.#x=y}inc(){return ++this.#x}}let a=new A;a.x=7;Object.freeze(a);return a.inc()+a.x",
  "class A{get #x(){return this.v}set #x(u){this.v=3*u}put(v){this.#x=v;return this.#x}}return new A().put(3)",
  "class A{#f(){return this.x}x=4;g=this.#f();go(){return this.#f.name+this.g}} return new A().go()",
  "class A{static #x=3;static get(){return this.#x}}class B extends A{}return B.get()",
  "class A{#x;static has(o){return #x in o}}let a=new A;return A.has(a)&&!A.has(Object.create(a))&&!A.has({})",
  "class A{#x;has(v){return #x in v}}return new A().has(null)",
  "let n=1;class A{[n++]=n;static [n++]=n;static {n*=3;var y=7;this.x=y}static z=this.x+n; [n++](){return n}}return JSON.stringify([n,A.x,A.z,A[2],new A,typeof y])",
  "let f=()=>class C {#x=3; has(v){return #x in v}};let A=f(),B=f();return new A().has(new B())",
  "class A{#x=4; get(o){return o?.#x}}return new A().get()",
  "class A{#x;get(){return this.#x}}return A.prototype.get.call({})",
  "class A{#x=3; static read(o){return o.#x}}return A.read(Object.create(new A))",
  "class A{#x; static {const a=new A; this.answer=#x in a}}return A.answer",
  "const C=class{static b=this.name;x=()=>1; #y=function(){}; get(){return this.x.name+this.#y.name}};return C.b+new C().get()",
  "const obj={[\"f\" + 1]:class {static v=this.name}};return obj.f1.v",
  "const A=class Named{static self=Named;};return A===A.self&&A.name===\"Named\"&&typeof Named===\"undefined\"",
  "let x=5;class C{[C.name](){}}return x",
  "class C{x=1; static f(){return C}};const B=C;C=null;return new B().x+B.f().name",
  "class A{[\"constructor\"](){return 5}static [\"name\"](){return 9}}return new A().constructor()+A.name()",
  "class A{x; get y(){return 3}static f(a,b=2){return a}}return JSON.stringify([Object.keys(new A),Object.keys(A.prototype),Object.getOwnPropertyNames(A.prototype),A.f.length])",
  "class A{#x=3;#m(){} f(){this.#m=8}}return new A().f()",
  "class A{static {var local=14; this.f=()=>local} static {let local=10;this.z=local}}return A.f()+A.z",
  "class C{f(){return 3}}return C()",
  "class C{constructor(x,y,z=3){} f(){} }return C.length+\":\"+C.prototype.f.length+\":\"+C.prototype.f.name",
  "class 考 {#π=3; get x(){return this.#π}} const café=new 考;return café.x+考.name",
]);

compare('heap derived construction, field order and super references match Node', [
  "class A{constructor(x){this.a=x;this.target=new.target.name}f(x){return this.a+x}}class B extends A{b=4; f(x){return super.f(x)+this.b}}let b=new B(2);return b.f(3)+b.target+(b instanceof A)+(b instanceof B)",
  "class A{static get x(){return this.y}get v(){return this.n}set v(x){this.n=x+10}}class B extends A{static y=5; static f(){return super.x}n=1;g(){return super.v++ + this.n}}return B.f()+new B().g()",
  "class A{constructor(...xs){this.xs=xs}}class B extends A{#x=this.xs.length;constructor(x,...ys){super(x,...ys)}get x(){return this.#x}}return new B(2,3,4).x",
  "class A {}class B extends A{constructor(){return {}}}return new B instanceof B",
  "class B extends null {constructor(){return Object.create(new.target.prototype)}}return Object.getPrototypeOf(B.prototype)===null&&new B instanceof B",
  "class B extends null {}return new B",
  "class B extends 3 {}",
  "class B extends (()=>{}) {}",
  "class A{}class B extends A{constructor(){this.a=1;super()}}return new B",
  "class A{}class B extends A{constructor(){}}return new B",
  "class A{}class B extends A{constructor(){super();return 1}}return new B",
  "let calls=0;class A{constructor(){calls++}}class B extends A{constructor(){super();try{super()}catch(e){this.x=e.name+calls}}}return new B().x",
  "class A {x=2;constructor(a=this.x){this.y=a}}class B extends A{z=this.y+3}return new B().z",
  "class A {constructor(x){this.x=x}}class B extends A {constructor(x){const fn=()=>super(x+1);fn()}}return new B(4).x",
  "class Base{constructor(o){return o}}class A extends Base{#x=7;static val(o){return o.#x}}let y=Object.freeze({});new A(y);return A.val(y)",
  "class Base{constructor(o){return o}}class A extends Base{#x=7}let y={};new A(y);new A(y)",
  "class A{}class B extends A{f(){return super.x}}let b=new B;Object.setPrototypeOf(B.prototype,{get x(){return this===b}});return b.f()",
  "let p={f(){return this.value}};let obj={__proto__:p,value:7, f(){return super.f()+1}};return obj.f()",
  "let obj={__proto__:null,f(){return delete super.x}};return obj.f()",
  "class A { get x(){return this.y}} class B extends A{ y=5; get z(){return (()=>super.x)()}} return new B().z",
  "class A{static foo(){return this.name}}class B extends A{static x=super.foo();static {this.y=super.foo()}}return B.x+B.y",
  "class Items extends Array{ #x=2; f(){return this.#x+this.length}}const x=new Items(1,2,3);let y=x.map(q=>q+1);return y.f()+\":\"+(y instanceof Items)",
  "class E extends Error{ name=\"Custom\"; }let e=new E(\"reason\");return e instanceof Error && e.toString()",
  "class A{}class B extends A{constructor(){super();this.x=()=>new.target.name}}class C extends B{}return new C().x()",
]);

compare('heap ArrayBuffers, typed views, transfers, species and DataView match Node', [
  "const b=new ArrayBuffer(8);const d=new DataView(b);d.setUint32(0,0x89abcdef,true);d.setInt16(4,-4);return [...new Uint8Array(b)].join()",
  "const b=new ArrayBuffer(8);const d=new DataView(b);d.setBigInt64(0,-3n);return d.getBigUint64(0)",
  "const a=new Uint8ClampedArray([NaN,-8,2.5,3.5,255.5]);return a.join()",
  "const a=new Float64Array([NaN,0,-0,-2,5,Infinity]).sort();return a[0]+\":\"+Object.is(a[1],-0)+\":\"+Number.isNaN(a.at(-1))",
  "let t=new Int16Array([-1,65536,0xffff,1.5,-2.8]);return t.join()",
  "let t=new BigInt64Array([0xffffffffffffffffn,1234n,-3n]);return t.reduce((x,y)=>x+y)",
  "return new Uint8Array([1n]).length",
  "let a=Uint16Array.from(new Set([1,2,3]),v=>v*3);return a.map((v,i)=>v-i).reduce((n,x)=>n+x,0)",
  "let a=Uint8Array.of(1,2,3,4);a.set(a.subarray(1),0);return [...a].join()",
  "let a=new Uint8Array(3);a[1]=42;a[\"-0\"]=6;a[\"01\"]=9;a[\"4\"]=7;return Object.keys(a).join()+\"/\"+a[1]",
  "let a=new Uint8Array(2);return Reflect.deleteProperty(a,1)+\":\"+Reflect.defineProperty(a,0,{configurable:false})",
  "let b=new ArrayBuffer(8,{maxByteLength:16});let a=new Uint8Array(b),c=new Uint8Array(b,0,4);a[3]=7;b.resize(2);let s=[a.length,c.length];b.resize(10);return s+\":\"+[a.length,c.length,c[3],b.resizable]",
  "let b=new ArrayBuffer(5,{maxByteLength:10});let d=new DataView(b,1);b.resize(9);return d.byteLength",
  "let a=Uint8Array.of(4,3,2,1);let b=a.buffer.transfer(6);return a.byteLength+\":\"+a.buffer.detached+\":\"+new Uint8Array(b).join()",
  "let b=new ArrayBuffer(4);let d=new DataView(b);b.transfer();return d.getUint8(0)",
  "let b=new ArrayBuffer(2);let d=new DataView(b);return d.getFloat64(0)",
  "let t=new Uint32Array([2,9,3,1]);let s=t.toSorted().with(-1,7).toReversed();return t.join()+\";\"+s.join()",
  "let a=Uint16Array.of(2,4,6,8);return a.slice(1,3).buffer!==a.buffer&&a.subarray(1,3).buffer===a.buffer",
  "class Bytes extends Uint8Array {sum(){return this.reduce((a,b)=>a+b)}} return new Bytes([1,2,3]).filter(x=>x>1).sum()",
  "class A extends Uint8Array{static get [Symbol.species](){return Float32Array}}const a=new A([1,2]);let b=a.map(x=>x/2);return b[0]+\":\"+(b instanceof Float32Array)",
  "const a=new DataView(new ArrayBuffer(8));a.setFloat64(0,-0);return Object.is(-0,a.getFloat64(0)) && a.getUint8(0)===128",
  "return ArrayBuffer.isView(new DataView(new ArrayBuffer(2)))&&ArrayBuffer.isView(new Int32Array())&&!ArrayBuffer.isView([])",
  "let x=new Uint8Array(1);let log=\"\";x[3]={valueOf(){log+=\"v\";return 2}};return log",
  "return Object.prototype.toString.call(new Uint8ClampedArray())+Uint16Array.BYTES_PER_ELEMENT",
]);

compare('heap tagged templates and function source text match Node', [
  "function tag(strings,...values){return JSON.stringify([strings,strings.raw,values])}return tag`hello\\n${1+3} end\\u0041`",
  "function t(q){return q[0]===undefined&&q.raw[0]===\"a\\\\unicode\"}return t`a\\unicode`",
  "const t=q=>JSON.stringify([Object.isFrozen(q),Object.isFrozen(q.raw),Object.getOwnPropertyDescriptor(q,\"raw\")]);return t`x`",
  "let q;function tag(parts){return q?q===parts:(q=parts)} function f(){return tag`x`}f();return f()",
  "let tag=p=>p;return tag`same`!==tag`same`",
  "const factory=()=>()=>((p)=>p)`ok`;return factory()()===factory()()",
  "let obj={v:3,tag(q,a){return this.v+a+q[0]}};return obj.tag`foo${4}`",
  "let log=\"\";let o={get x(){log+=\"g\";return q=>log+=\"t\"}};o.x`${log+=\"e\"}`;return log",
  "let tag=p=>{p[0]=\"oops\"};return tag`x`",
  "let f=function /*inside*/ f(x = 3) { /*π*/ return x; };return f.toString()",
  "function go /*a*/ (a) { /*empty*/ }return String(go)",
  "const π = x=> x+\"🚗\";const g=(x, y) => π(x)+y ;return g.toString()",
  "let o={foo /*c*/ (a) {return a+1}, get x(){return 3}};return o.foo.toString()+\" / \"+Object.getOwnPropertyDescriptor(o,\"x\").get.toString()",
  "class X { constructor(x){ this.x=x; } static z (a) {return a} }return X.toString()+\" | \"+X.z.toString()",
  "class F{#foo() {}; f(){return this.#foo.toString()}}return new F().f()",
  "const f = function(){\r\n  return \"a\\\\b\";\r\n};return String(f)",
  "let f = (v)=> /*\\u200b*/ v;return Function.prototype.toString.call(f)",
  "let f=function redef(){};Object.defineProperty(f,\"name\",{value:\"newName\"});return f.toString()",
  "const a=Math.abs;Object.defineProperty(a,\"name\",{value:\"changed\"});return String(a)",
  "return String(Function.prototype)+String(Array.prototype[Symbol.iterator])+String(RegExp.prototype[Symbol.split])",
  "return (function x(){}).bind({}).toString()",
  "return Function.prototype.toString.call({})",
  "let f=()=>\"x\\n#eval 1\\n\\\"\";return String(f)",
  "class X { static /* c */ get x (){return 3} static [2](){} static /**/ #z(){} static get z(){return this.#z}}return Object.getOwnPropertyDescriptor(X,\"x\").get.toString()+X[2]+X.z",
]);

compare('heap string hooks, substitution templates and callbacks match Node', [
  "return \"abcaabc\".replace(\"abc\", \"[$&]$`\")",
  "return \"abc\".replaceAll(\"\",(x,i)=>i)",
  "return \"aKábK\".replaceAll(/k/giu,\"xyz\")",
  "let calls=[];const s=\"a1a2\";let t=s.replace(/(?<letter>a)(\\d)/g,(m,a,b,i,s,groups)=>{calls.push([m,i,groups.letter,s]);return b+a});return t+JSON.stringify(calls)",
  "return \"bbcc\".replace(/b(c)?/, \"$1-$2-$$-$99\")",
  "return JSON.stringify(\"a.b::\".split(/(\\.)|:/))",
  "return \"xyz\".split(\"\",2).join(\"-\")",
  "return \"a😀😃\".split(/(?:)/u).length",
  "let re=/\\w+/g;re.lastIndex=3;return [...\"ab xx yy\".matchAll(re)].map(m=>m[0]+m.index).join()+re.lastIndex",
  "return \"🐕AB\".match(/./gu).join(\"|\")",
  "return \"abc\".search(\"(?=c)\")",
  "let r=/a/;return \"a\".matchAll(r)",
  "return \"a\".replaceAll(/a/,\"b\")",
  "let obj={[Symbol.match](it){return this===obj?it.length:-1}};return \"abc\".match(obj)",
  "let count=0,p={[Symbol.replace](s,r){return s+r+this.x},x:42};return \"x\".replaceAll(p,\"y\")",
  "let obj={get [Symbol.split](){return function(s,n){return n+s}}};return \"a\".split(obj,3)",
  "return String.raw`hi\\x20${42}\\nend`",
  "let v={raw:{0:\"foo\",length:3,2:\"bar\"}};return String.raw(v,\"a\",\"b\",\"c\")",
  "return \"🍋αβγ\".substr(-2,1)",
  "return \"hello\".anchor(\"a\\\"b\")+\"x\".bold()",
  "return \"e\\u0301\".localeCompare(\"é\")",
  "return \"πŁς\".toLocaleUpperCase()+\"ΣΟΣ\".toLocaleLowerCase()",
  "const log=[];let s={toString(){log.push(\"string\");return \"abc\"}};let q={get [Symbol.match](){log.push(\"read\");return ()=>(log.push(\"call\"),\"x\")}};String.prototype.match.call(s,q);return log.join()",
  "return \"abc\".replace({[Symbol.replace](s,r){return r(s)}},s=>s.length)",
]);

compare('heap proxies, invariants, revocation and forwarded receivers match Node', [
  "let seen=[];let p=new Proxy({x:2},{get(t,k,r){seen.push(k);return Reflect.get(t,k,r)*2},set(t,k,v,r){seen.push(\"=\"+k);return Reflect.set(t,k,v+1,r)}});p.x++;return [p.x,...seen].join()",
  "let p=new Proxy(Object.freeze({x:1}),{get(){return 2}});return p.x",
  "let t=Object.preventExtensions({a:1});return \"a\" in new Proxy(t,{has(){return false}})",
  "let t=Object.seal({a:1});return delete new Proxy(t,{deleteProperty(){return true}}).a",
  "let p=new Proxy({x:1,y:2},{ownKeys(){return [\"y\",\"x\"]}});return JSON.stringify(p)",
  "return Reflect.ownKeys(new Proxy({},{ownKeys(){return [\"x\",\"x\"]}})).length",
  "return Object.getOwnPropertyDescriptor(new Proxy(Object.freeze({x:1}),{getOwnPropertyDescriptor(){return {value:9}}}),\"x\").value",
  "let rev=Proxy.revocable([1,2],{});let v=Array.isArray(rev.proxy);rev.revoke();rev.revoke();try{Array.isArray(rev.proxy)}catch(e){return v+e.name}",
  "let r=Proxy.revocable(function(){return 3},{});r.revoke();return typeof r.proxy",
  "let f=new Proxy(x=>x*2,{apply(t,recv,args){return recv.a+Reflect.apply(t,recv,args)}});let o={a:1,f};return o.f(3)",
  "function A(x){this.x=x;this.nt=new.target}let P=new Proxy(A,{});let a=new P(4);return a.nt===P && a.x===4 && a instanceof A",
  "let P=new Proxy(class A{},{construct(t,a,n){return {x:a[0]+2,nt:n}}});let y=new P(5);return y.x+\":\"+(y.nt===P)",
  "let P=new Proxy(function(){},{construct(){return 0}});return new P()",
  "let p=new Proxy({},{defineProperty(t,k,d){t.a=d.value+2;return true}});Object.defineProperty(p,\"x\",{value:3,configurable:true});return p.a",
  "let t={get value(){return this===p}};let p=new Proxy(t,{});return p.value",
  "let p=new Proxy({}, {getPrototypeOf(){return null}});return Object.getPrototypeOf(p)===null",
  "let p=new Proxy({}, {setPrototypeOf(){return false}});return Reflect.setPrototypeOf(p,null)",
  "return Object.isExtensible(new Proxy({}, {isExtensible(){return false}}))",
  "return Object.preventExtensions(new Proxy({}, {preventExtensions(){return true}}))",
  "let rev=Proxy.revocable({x:5},{get(t,k){rev.revoke();return t[k]}});return rev.proxy.x",
  "class C{#x=3;get x(){return this.#x}}return new Proxy(new C,{}).x",
  "let t=[1,2];let seen=[];let p=new Proxy(t,{get(t,k,r){seen.push(k);return Reflect.get(t,k,r)}});let m=p.map(x=>x+1);return m.join()+\":\"+seen.join()",
  "let p=new Proxy(function x(){},{});return p.toString()",
  "let p=new Proxy(function F(){},{get(t,k){if(k===\"prototype\"){r.revoke();return undefined}return t[k]}});let r=Proxy.revocable(p,{});return Reflect.construct(Object,[],r.proxy).constructor.name",
]);

compare('heap generator suspension, arguments, throws and return match Node', [
  "function* g(){let x=yield 3;yield x*2;return 10}let it=g();return JSON.stringify([it.next(5),it.next(4),it.next(),it.next()])",
  "let events=[];function* g(x=events.push(1)){events.push(2);yield x;events.push(3)}let it=g();let a=events.join();it.next();let b=events.join();it.return();return [a,b,events].join(\"/\")",
  "function* g({x}){yield x}let x=g(null);return 1",
  "let hit=0;function* g(){try{hit++;yield 3}finally{hit+=2}}let it=g();return JSON.stringify([it.return(7),hit,it.next()])",
  "function* g(){try{yield 1}catch(e){yield e+1}finally{yield 0}return -1}let it=g();return JSON.stringify([it.next(),it.throw(7),it.next(),it.next()])",
  "function* g(){try{yield 1}finally{yield 2}}let it=g();return JSON.stringify([it.next(),it.return(8),it.next(9)])",
  "function* g(){try{yield 1}finally{return 2}}let it=g();it.next();return it.return(7).value",
  "let a={v:1};function* g(){yield a.v;yield a.v}let it=g();let v=it.next().value;a.v=5;return v+it.next().value",
  "let log=[];function* g(){try{yield* [1,2,3]}finally{log.push(\"closed\")}}for(let q of g()){log.push(q);if(q>1)break}return log.join()",
  "let g=function* f(x){if(x>0){yield* f(x-1);yield x}};return Array.from(g(5)).join()",
  "class Base {f(){return this.v}}class C extends Base{v=7;*go(){yield super.f();yield this.v+1}}return [...new C().go()].join()",
  "let o={v:2,*f(){yield this.v;yield 5}};return [...o.f()].join()",
  "function* f(){let x;try{it.next()}catch(e){x=e.name}yield x}const it=f();return it.next().value",
  "function* f(){throw 1}const it=f();try{it.next()}catch(e){}try{it.throw(42)}catch(e){return e}",
  "function* f(){yield 3}const it=f();try{it.throw(42)}catch(e){return e+\":\"+it.next().done}",
  "function* f(){yield 3}return new f()",
  "function* f(){yield 3}let it=f();return it[Symbol.iterator]()===it && it instanceof f && Object.getPrototypeOf(it)===f.prototype",
  "function* f(){}return Object.prototype.toString.call(f)+Object.prototype.toString.call(f())+f.constructor.name",
  "function* g(){for(let i=0;i<3;++i){yield ()=>i}}return [...g()].map(f=>f()).join()",
  "function* g(){try{throw 9}finally{yield 1}}let it=g();it.next();try{it.next()}catch(e){return e}",
  "let g=function*(){yield;yield undefined;return yield 4};let it=g();return JSON.stringify([it.next(),it.next(),it.next(),it.next(15)])",
  "function* g(){try{for(const x of [2,3]){yield x; if(x===3)throw 5}}catch(e){yield e+1}}return [...g()].join()",
  "function* g(a,...xs){yield a;yield* xs;return arguments.length}let i=g(1,2,3);return JSON.stringify([i.next(),i.next(),i.next(),i.next()])",
  "function* g(){yield \"outer\";let r=yield* (function*(){let v=yield \"inner\";return v+1})();return r*2}const it=g();return JSON.stringify([it.next(),it.next(),it.next(3)])",
]);

compare('heap yield delegation, forwarded results and cleanup match Node', [
  "let n=0;const r={get value(){n++;return 8},done:false};const it={[Symbol.iterator](){return this},next(){return r}};function* g(){yield* it}return g().next()===r&&n===0",
  "let xs=[];const it={[Symbol.iterator](){return this},next(v){xs.push(arguments.length,String(v));return {done:xs.length>2,value:4}}};function* g(){return yield* it}let i=g();i.next(4);i.next(7);return xs.join()",
  "let closed=0;const it={[Symbol.iterator](){return this},next(){return{done:false}},return(){closed++;return {}}};function* f(){yield* it}let i=f();i.next();try{i.throw(4)}catch(e){return e.name+closed}",
  "const it={[Symbol.iterator](){return this},next(){return {done:false}},return(){throw 7}};function* f(){yield* it}let i=f();i.next();try{i.throw(4)}catch(e){return e}",
  "function* g(){return (yield* [4,5])+1}let i=g();i.next();return i.return(9).value",
  "function* sub(){try{yield 1}catch(e){return e+3}}function* g(){return 2*(yield* sub())}let i=g();i.next();return i.throw(4).value",
  "function* sub(){try{yield 1}finally{yield 2}}function* f(){return 2*(yield* sub())}let i=f();return JSON.stringify([i.next(),i.return(4),i.next()])",
  "function* f(){try{yield* { [Symbol.iterator](){return this},next(){return 3}}}catch(e){yield e.name}}return [...f()].join()",
  "let t=[];function* g(){try{try{yield 1}finally{t.push(2);yield 3}}finally{t.push(4);yield 5}}let i=g();i.next();i.return(6);i.return(7);let x=i.next();return t+\":\"+x.value",
  "let t=0;let it={[Symbol.iterator](){return this},next(){return {value:++t}},return(v){return {value:v+1,done:true}}};function* g(){return 2*(yield* it)}let i=g();i.next();return i.return(7).value",
  "let i=(function*(){try{yield 2}finally{yield 3}})();let log=[];let a=[i.next(),i.throw(5)];try{i.next()}catch(e){log.push(e)}return JSON.stringify([a,log])",
  "let flag=0;function* g(){try{yield 1;yield 2}finally{flag=8}}const [v]=g();return v+flag",
]);

compare('heap iterator helpers, generator pipelines and nested cleanup match Node', [
  "return Iterator.from([1,2,3,4]).map((x,i)=>x+i).filter(x=>x>2).take(2).toArray().join()",
  "function* seq(){let a=0,b=1;for(;;){yield a;[a,b]=[b,a+b]}}return seq().drop(3).take(5).toArray().join()",
  "let c=0;function* g(){try{yield 1;yield 2}finally{c++}}let v=g().some(x=>x===1);return c+\":\"+v",
  "let log=[];function* outer(){try{yield 3}finally{log.push(\"outer\")}}function* inner(x){try{yield x;yield 2}finally{log.push(\"inner\")}}let h=outer().flatMap(inner);h.next();h.return();return log.join()",
  "let n=0;let h=Iterator.from([2,5,7]).map(x=>++n+x);let before=n;let y=h.next().value;return [before,y,n].join()",
  "return Iterator.from(\"A🍕B\").map(c=>c.length).reduce((a,x)=>10*a+x,0)",
  "let i=0;let it={next(){return i===3?{done:true}:{value:i++}}};return Iterator.from(it).toArray().join()",
  "return new Map([[2,4],[1,3]]).entries().flatMap(p=>p).toArray().join()",
  "return Iterator.from([]).reduce((x,y)=>x+y)",
  "return Iterator.from([0,2,4]).every(x=>x%2===0)&&Iterator.from([1,3,6]).find(x=>x>3)===6",
  "let a=[1,2].values();return Iterator.from(a)===a && (a instanceof Iterator)",
  "let t=0;new Set([4,7]).values().forEach((x,i)=>t+=x*i);return t",
  "return Iterator.from([1,2]).take(-0.5).toArray().length",
  "return Iterator.from([1,2]).drop(-1).toArray().length",
  "return Iterator.from([1,2]).take(NaN).toArray().length",
  "return Iterator.from([1,2]).flatMap(x=>\"abc\").toArray().length",
  "return new Iterator()",
  "class Counter extends Iterator {i=0; next(){return {value:this.i++,done:false}}}return new Counter().take(4).reduce((a,b)=>a+b)",
  "let h=[1,2].values().map(x=>h.next());try{h.next()}catch(e){return e.name+h.next().done}",
  "let c=0;function* g(){try{yield 1}finally{c+=9}}try{g().map(()=>{throw 3}).next()}catch(x){return x+c}",
  "let a=[1,2,3].values().filter(x=>x!==2);return Object.prototype.toString.call(a)+a[Symbol.iterator]().toArray()",
  "return Iterator.prototype[Symbol.iterator].call(7)",
]);

test('heap module cycles preserve live bindings, namespace identity and initialization order', async t => {
  const root = 'test/javascript/live/';
  const deps = ['base.mjs', 'left.mjs', 'right.mjs', 'barrel.mjs'];
  const result = spawnSync(cli, ['--heap', '--namespace', 'Live', root + 'main.mjs',
    ...deps.flatMap(name => ['--module', name + '=' + root + name])],
  { encoding: 'utf8', timeout: 60_000 });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.stderr, '');

  const fixture = await import('./javascript/live/main.mjs');
  // ModuleNamespaceCreate orders all string keys by UTF-16 code unit.
  // Node 22 lists array-index strings in numeric order here.
  const properties = JSON.parse(fixture.properties());
  properties[0].sort();
  assert.deepEqual(properties[0].slice(0, 2), ['10', '2']);
  const expectedExports = ['identity', 'write', 'metadata', 'source', 'default', 'bindings'];
  const checks = expectedExports.map((name, i) =>
    '#eval checkCase ' + i + ' (Live.«' + name + '» []) (.ok ' + scalar(fixture[name]()) + ')\n'
  ).join('');
  const log = verify(t, result.stdout + harness + checks + `
#eval checkCase 6 (Live.properties []) (.ok ${scalar(JSON.stringify(properties))})
private def shared : Bool := Id.run do
  let ([first], .done) := run 20000 (Live.inc []) | return false
  if first.result != .returned (.nat 1) then return false
  let second := resumeCall Live.ts_program first.world "default" []
  return observe 2000 second == .returned (.nat 1)
#guard shared
`);
  if (log != null) assert.equal(log.trim(), '');
});

compareAsync('heap async functions preserve frames, rejection and execution order', [
  "return await 5",
  "const x=await Promise.resolve(3);const y=await Promise.resolve(4);return x*y",
  "try{return await Promise.reject(7)}catch(e){return 1+e}",
  "try{await null;return 3}finally{return await Promise.resolve(4)}",
  "let log=[];const p=(async()=>{log.push(1);await null;log.push(3)})();log.push(2);await p;return log.join()",
  "const obj={n:3,async method(x){await 0;const add=async()=>arguments[0]+this.n;return add()}};return await obj.method(4)",
  "class A{foo(){return this.a}}class C extends A{a=8;async f(){await 0;return super.foo()}}return new C().f()",
  "let a=1;const o={get then(){a++;return r=>{a*=3;r(1);r(10);throw 7}}};let v=await o;return a+v",
  "let f=async ({a})=>a;let p=f(null);try{await p}catch(e){return e.name+(p instanceof Promise)}",
  "let n=0;async function f(k){if(!k)return n;await k;++n;return f(k-1)}return await f(10)",
  "const log=[];let thenable={then(r){log.push(\"then\");r(3)}};let p=(async()=>{log.push(\"enter\");let a=await thenable;log.push(a)})();log.push(\"sync\");await p;return log.join()",
  "const f=async x=>{try{await x}finally{await 0}};try{await f(Promise.reject(9))}catch(e){return e}",
  "let f=async()=>0;return Object.getPrototypeOf(f).constructor.name+Object.prototype.toString.call(f)+f.name",
  "async function g(){};return new g()",
  "let x=0;const p=Promise.resolve(5);p.then=undefined;let y=await p;return x+y",
  "let x=0;for(let i=0;i<4;i++){x+=await Promise.resolve(i)}return x",
  "async function f(){throw new RangeError(\"x\")}return f()",
  "const x=await (async function(){return this.k+await 9}).call({k:1});return x",
  "return await Promise.resolve(1).then(async n=>{await n;return n+2})",
  "const p=Promise.resolve();Object.defineProperty(p,\"constructor\",{get(){throw 15}});try{await p}catch(e){return e}",
  "const a={x:3};let x=a.x+=await (async()=>{a.x=5;return 2})();return x+a.x",
  "return (await Promise.resolve(async()=>1))()",
]);

compareAsync('heap Promise settlement, thenables, jobs and combinators match Node', [
  "return Promise.resolve(7).then(x=>x*3)",
  "return await new Promise((resolve,reject)=>{resolve(2);reject(4);throw 8})",
  "let log=[];const p=Promise.resolve(0);p.then(()=>{log.push(1);p.then(()=>log.push(3))});p.then(()=>log.push(2));await p;log.push(5);await p;return log.join()",
  "return (await Promise.all([Promise.resolve(1),2,{then(r){r(3)}}])).join()",
  "return JSON.stringify(await Promise.allSettled([Promise.reject(\"why\"),3,Promise.resolve(7)]))",
  "return await Promise.any([Promise.reject(4),Promise.resolve(5)])",
  "return await Promise.race([1,2,3])",
  "try{await Promise.any([Promise.reject(7),Promise.reject(3)])}catch(e){return e.name+e.errors.join()}",
  "const {promise,resolve,reject}=Promise.withResolvers();resolve(5);reject(4);return await promise",
  "let cb;const p=new Promise(r=>cb=r);cb(p);try{await p}catch(e){return e.name}",
  "let q=Promise.resolve(3).then(()=>q);try{await q}catch(e){return e.name}",
  "const log=[];const v=await Promise.resolve(3).finally(()=>{log.push(4);return Promise.resolve(5)});return v+log.join()",
  "try{await Promise.reject(8).finally(()=>Promise.reject(10))}catch(e){return e}",
  "class P extends Promise{}const p=P.resolve(6), q=p.then(x=>x+1);return [p===P.resolve(p),q instanceof P,await q].join()",
  "class P extends Promise{static get [Symbol.species](){return Promise}}const p=P.resolve(4).then(x=>x+2);return [p instanceof P,p instanceof Promise,await p].join()",
  "try{await new Promise(()=>{null.x})}catch(e){return e.name}",
  "try{await Promise.resolve({get then(){throw 8}})}catch(e){return e}",
  "return new Promise(null)",
  "return Promise(()=>{})",
  "return await Promise.reject(\"oops\").catch(e=>e+\"!\")",
  "function* g(){yield Promise.resolve(7);yield 8}return (await Promise.all(g())).join()",
  "let p=Promise.resolve(3);return (p instanceof Promise) && Promise.resolve(p)===p",
  "const a=[];const p=Promise.resolve(4);await Promise.all([p.then(x=>a.push(x)),p.then(()=>a.push(5))]);return a.join()",
]);

test('heap jobs distinguish initial completion, settlement, pending and an unbounded queue', t => {
  const code = translate(`
    let n=0;
    export function schedule(){ Promise.resolve().then(()=>n++); return n }
    export function current(){return n}
    export function empty(){return Promise.race([])}
    export function loop(){const f=()=>Promise.resolve().then(f);return f()}
    export function later(){return Promise.try((x,y)=>x*y, 3, 4)}
    export function reject(){return Promise.reject(9n)}
  `);
  verify(t, code + `
open Leaner.Source.Heap
def afterJobs : Bool := Id.run do
  let ([initial], .done) := run 3000 (Generated.schedule []) | return false
  if initial.result != .returned (.nat 0) then return false
  let ([endOfTurn], .done) := run 3000 (drain Generated.ts_program initial.world) | return false
  let s := resumeCall Generated.ts_program endOfTurn.world "current" []
  return observe 2000 s == .returned (.nat 1)
#guard afterJobs
#guard observe 4000 (awaitEntry Generated.ts_program "empty" []) == .blocked "pending Promise without scheduled jobs"
#guard observe 3000 (awaitEntry Generated.ts_program "loop" []) == .exhausted
#guard observe 3000 (awaitEntry Generated.ts_program "later" []) == .returned (.nat 12)
#guard observe 3000 (awaitEntry Generated.ts_program "reject" []) == .threw (.prim (.bigint 9)) none
`);
});

test('GetValue saves the converted property key for assignment and update', t => {
  // ECMA-262 2025 §§6.2.5.5–6. Node 22 can coerce an object key twice.
  const program = translate(`
    export function update(){
      let i=0n;let obj={a:3n,b:4n},key={toString(){return ++i===1n?"a":"b"}};
      let x=obj[key]++;return obj.a*100n+obj.b*10n+x
    }
    export function compound(){
      let n=0, key={toString(){if(++n>1)throw 9;return "x"}}, o={x:3};
      o[key] += 2; return o.x;
    }
    export function logical(){
      let n=0, key={toString(){n++;return "x"}}, o={x:0};
      o[key] ||= 2; o[key] &&= 3; o[key] ??= 4; return 10*n+o.x;
    }
    export function deferred(){
      let n=0, key={toString(){return "" + n}}, o={};
      o[key] = ++n; return o[1];
    }
    export function nullish(){
      let n=0, key={toString(){n++;return "x"}};
      try{null[key]++}catch{}
      try{null[key] ||= 2}catch{}
      const o={__proto__:null, f(){super[key]+=1}};
      try{o.f()}catch{}return n;
    }
    export function parent(){
      let n=0, key={toString(){return ++n===1?"a":"b"}};
      const o={__proto__:{a:4,b:8}, f(){return ++super[key]}};
      return o.f()+o.a+n;
    }
  `);
  verify(t, program + `
open Leaner.Source.Heap
#guard observe 4000 (Generated.update []) == .returned (.prim (.bigint 443))
#guard observe 4000 (Generated.compound []) == .returned (.nat 5)
#guard observe 4000 (Generated.logical []) == .returned (.nat 33)
#guard observe 4000 (Generated.deferred []) == .returned (.nat 1)
#guard observe 4000 (Generated.nullish []) == .returned (.nat 0)
#guard observe 4000 (Generated.parent []) == .returned (.nat 11)
`);
});

compareAsync('heap for await handles sync and async iterators, closing and labelled control', [
  "let s=0n;for await(const x of [1n,Promise.resolve(2n),{then(f){f(4n)}}])s+=x;return s",
  "let s='';for await(let c of '𐀀ab')s+=c+'|';return s",
  "let a=[];for await(const [x,y=x+1] of [[2],[5,9]])a.push(()=>x+y);return a.map(f=>f()).join(',')",
  "let i=0;const xs={[Symbol.asyncIterator](){return this},async next(){return {done:i===2,value:++i}}};let s=0;for await (var x of xs) s+=x;return s+x",
  "let s='';const a={i:0,[Symbol.asyncIterator](){return this}, get next(){s+='n';return function(){s+=arguments.length;return{get value(){s+='v';return 1},done:this.i++===2}}}};for await(const x of a)s+=x;return s",
  "let n=0;for await(let x of {[Symbol.asyncIterator](){return{next(){return {value:Promise.resolve(4)}}}}}){n=Number(x instanceof Promise);return n*10+await x}",
  "let xs={[Symbol.asyncIterator]:null,*[Symbol.iterator](){yield Promise.resolve(11)}};for await(let x of xs)return x",
  "let xs={[Symbol.asyncIterator]:1,*[Symbol.iterator](){yield 1}};for await(let x of xs)return x",
  "let k=0;try{for await(const x of {[Symbol.asyncIterator](){return this},next(){throw 3},return(){k=9}}){}}catch(e){return k+e}",
  "let k=0;try{for await(const x of {[Symbol.asyncIterator](){return this},next(){return Promise.reject(3)},return(){k=9}}){}}catch(e){return k+e}",
  "let k=0;try{for await(const x of {[Symbol.asyncIterator](){return this},next(){return {get done(){throw 5}}},return(){k=9}}){}}catch(e){return k+e}",
  "let k=0;try{for await(const x of {[Symbol.asyncIterator](){return this},next(){return {get value(){throw 5}}},return(){k=9}}){}}catch(e){return k+e}",
  "let k=0;try{for await(const [x] of {[Symbol.asyncIterator](){return this},next(){return {value:1}},async return(){k=7;throw 4}}){}}catch(e){return k+(e instanceof TypeError)}",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(){return {}},async return(){s+=arguments.length;await 0;s+='r';return {}}};try{for await(let x of xs){s+='b';break}}finally{s+='f'}return s",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(){return {}},async return(){s+='r';throw 4}};try{for await(let x of xs){throw 7}}catch(e){return s+e}",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(){return {}},async return(){s+='r';throw 4}};try{for await(let x of xs){return 7}}catch(e){return s+e}",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},get return(){throw 4}};try{for await(let x of xs){throw 7}}catch(e){return e}",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},get return(){throw 4}};try{for await(let x of xs){break}}catch(e){return e}",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},return(){return 1}};for await(let x of xs)break",
  "let s='';function* f(){try{yield 'b'}finally{s+='c'}}for await(const x of f()){s+=x;break}return s",
  "let s='';function f(y){return {[Symbol.asyncIterator](){return this},next(){return {value:y}},async return(){await 0;s+=y;return {}}}}a:for await (let x of f('o')){for await (let y of f('i')){break a}}return s",
  "let n=0;outer:for await(const x of [1,2,3]){for await(const y of [1,2]){n+=x*y;if(y===1)continue outer}}return n",
  "let s='';let xs={[Symbol.iterator](){return this},next(){s+=arguments.length;return{value:1}},return(){s+=arguments.length;return {done:false,value:{then(f){s+='c';f(9)}}}}};for await(let x of xs){s+=x;break}return s",
  "let s='';let xs={[Symbol.iterator](){return this},next(){return{done:true,get value(){s+='v';return {then(f){s+='d';f()}}}}}};for await(let x of xs){}return s",
  "let s='';for await(const x of [1,2]){s+=x;await 0;continue}return s",
  "let o={};for await(o.x of [3,5,7]){}return o.x",
  "let x=[4];for await(let x of x)return x",
  "let s='';let p=Promise.resolve().then(()=>s+='a').then(()=>s+='b').then(()=>s+='c');for await(const x of [1,2])s+=x;return s",
]);

test('async-from-sync closes a suspended iterator on value rejection', t => {
  // ECMA-262 §27.1.6.4. The Node version used by CI predates this change.
  const program = translate(`
    export async function run(done, poison){
      let log = "";
      let v = poison ? Promise.resolve(1) : Promise.reject("reject");
      if(poison) Object.defineProperty(v,"constructor",{get(){throw "getter"}});
      let xs = {
        [Symbol.iterator](){return this},
        next(){return {value:v,done}},
        return(){log += "close:";throw "ignored"}
      };
      try{for await(const x of xs){break}}catch(e){log += e}
      return log;
    }
  `);
  verify(t, program + `
open Leaner.Source.Heap
def run (done poison : Bool) :=
  observe 4000 (awaitEntry Generated.ts_program "run" [.bool done, .bool poison])
#guard run false false == .returned (.str "close:reject")
#guard run true false == .returned (.str "reject")
#guard run false true == .returned (.str "close:getter")
#guard run true true == .returned (.str "getter")
#print axioms AsyncIterators.closed_throw
#print axioms AsyncIterators.closed_rejection
`);
});

compare('heap shared buffers, single-agent atomics and immediate waits match Node', [
  "let b=new SharedArrayBuffer(4), a=new Int32Array(b);return [Atomics.store(a,0,13),Atomics.add(a,0,5),Atomics.sub(a,0,1),Atomics.load(a,0)].join()",
  "let a=new Uint8Array(new SharedArrayBuffer(1));return [Atomics.store(a,0,511),Atomics.and(a,0,23),Atomics.or(a,0,64),Atomics.xor(a,0,3),a[0]].join()",
  "let a=new Int8Array(new SharedArrayBuffer(1));Atomics.store(a,0,129);return [Atomics.compareExchange(a,0,129,42),Atomics.compareExchange(a,0,43,8),Atomics.exchange(a,0,-3),a[0]].join()",
  "let a=new BigUint64Array(new SharedArrayBuffer(8));Atomics.store(a,0,-1n);return Atomics.add(a,0,3n)+a[0]",
  "let a=new BigInt64Array(new SharedArrayBuffer(16));Atomics.store(a,1,1n<<63n);return Atomics.sub(a,1,1n)-a[1]",
  "let a=new Int16Array([1]);return Atomics.add(a,0,2)*10+a[0]",
  "return Atomics.add(new Float64Array(1),0,2)",
  "return Atomics.store(new BigInt64Array(1),0,2)",
  "return Atomics.load(new Uint32Array(2),2)",
  "let a=new Int32Array(new SharedArrayBuffer(4));return Atomics.notify(a,0)+Atomics.notify(new Int32Array(2),0,1)",
  "let a=new Int32Array(new SharedArrayBuffer(4));return [Atomics.wait(a,0,1,0),Atomics.wait(a,0,0,0)].join()",
  "let a=new BigInt64Array(new SharedArrayBuffer(8));let r=Atomics.waitAsync(a,0,0n,0);return r.async+'/'+r.value",
  "let a=new Int32Array(new SharedArrayBuffer(4));let r=Atomics.waitAsync(a,0,1,0);return r.async+'/'+r.value",
  "return Atomics.wait(new Int32Array(1),0,1,0)",
  "return [0,1,2,3,4,5,8,16].map(Atomics.isLockFree).join()",
  "let b=new SharedArrayBuffer(2,{maxByteLength:16});let a=new Uint8Array(b);b.grow(10);Atomics.store(a,9,42);return [b.growable,b.byteLength,a.length,b.maxByteLength,a[9]].join()",
  "let b=new SharedArrayBuffer(4,{maxByteLength:16});let a=new DataView(b);a.setInt32(0,7,true);b.grow(12);a.setInt32(8,14,true);return Array.from(new Int32Array(b)).join()",
  "let b=new SharedArrayBuffer(4);let a=new Uint8Array(b);a[2]=7;let c=b.slice(1,3);a[2]=1;return new Uint8Array(c)[1]",
  "let b=new SharedArrayBuffer(4);return ArrayBuffer.prototype.slice.call(b)",
  "let b=new ArrayBuffer(4);return SharedArrayBuffer.prototype.slice.call(b)",
  "let b=new SharedArrayBuffer(5);return ArrayBuffer.prototype.transfer.call(b)",
  "let b=new SharedArrayBuffer(5,{maxByteLength:10});return b.grow(4)",
  "let b=new SharedArrayBuffer(5,{maxByteLength:10});return b.grow(11)",
  "return Object.prototype.toString.call(Atomics)+Object.prototype.toString.call(new SharedArrayBuffer(0))",
  "let a=new Int32Array(new SharedArrayBuffer(4));let x=Atomics.add(a,0,{valueOf(){a[0]=6;return 5}});return 100*x+a[0]",
  "class S extends SharedArrayBuffer{};let s=new S(2);return (s.slice() instanceof S)&&s instanceof SharedArrayBuffer",
]);

test('waiting for another agent or a timer blocks the single-agent model', t => {
  verify(t, translate(`
    export function wait(){
      try{return Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0)}
      catch{return 1}
    }
    export function pending(){
      return Atomics.waitAsync(new BigInt64Array(new SharedArrayBuffer(8)),0,0n,10);
    }
  `) + `
open Leaner.Source.Heap
#guard observe 3000 (Generated.wait []) == .blocked "pending Atomics.wait"
#guard observe 3000 (Generated.pending []) == .blocked "pending Atomics.waitAsync promise"
`);
});

compareAsync('heap async generators serialize sends, returns, exceptions and cleanup', [
  "async function* g(){yield 1;yield Promise.resolve(2);yield;return 9}let a=g();return JSON.stringify([await a.next(),await a.next(),await a.next(),await a.next(),await a.next()])",
  "async function* f(){let x=yield 5n;return x+2n}let i=f();return (await i.next(1n)).value+(await i.next(8n)).value",
  "let n=0;async function* g(x=++n){n+=2;yield ++n};let i=g();let s=''+n,p=i.next();s+=n;return s+(await p).value",
  "let s='';async function* g(){s+='a';await 0;s+='b';yield 2;s+='c';return 3}let i=g();let a=i.next(),b=i.next();s+='d';s+=(await a).value;return s+(await b).value",
  "async function* g(){yield 1;yield 2;return 3}let i=g();return JSON.stringify(await Promise.all([i.next(),i.next(),i.next(),i.next(),i.return(8)]))",
  "async function* g(){yield await 1;throw 3}let i=g();return JSON.stringify(await Promise.allSettled([i.next(),i.next(),i.throw(7),i.next()]))",
  "let n=0;async function* f(){try{yield 1}finally{n++}}let i=f();await i.return(8);return n+Number((await i.next()).done)",
  "let n=0;async function* f(){try{yield 1}finally{n++}}let i=f();try{await i.throw(4)}catch(e){return e+n+Number((await i.next()).done)}",
  "async function* f(){try{yield 1}catch(e){yield e+1}finally{yield 7}}let i=f();return JSON.stringify(await Promise.all([i.next(),i.throw(2),i.return(Promise.resolve(9)),i.next()]))",
  "async function* f(){try{yield 1}catch(e){yield e+1}finally{yield 7}}let i=f();await i.next();return JSON.stringify([await i.return(Promise.reject(3)),await i.next(),await i.next()])",
  "async function* f(){try{yield Promise.reject(3)}catch(e){yield e+1}}let s=0;for await(let x of f())s+=x;return s",
  "async function* f(){try{return Promise.reject(3)}catch(e){return e+1}}return (await f().next()).value",
  "async function* f(){yield 3;yield 4}let x=f();await x.next();await x.return(2);try{await x.throw(9)}catch(e){return e}",
  "async function* f(){return 5}let i=f();return JSON.stringify(await Promise.all([i.return(Promise.resolve(6)),i.next(),i.return(7)]))",
  "let h;async function* f(){h=i.next(2);yield 1;return 4}let i=f();return (await i.next()).value+(await h).value",
  "async function* f(x=((()=>{throw 5})())){yield x}try{f()}catch(e){return e}",
  "let x=1;class A{async *f(){yield this.x}}class B extends A{#n=8;get x(){return this.#n}async *f(){yield* super.f();return 9}}let i=new B().f();return JSON.stringify([await i.next(),await i.next()])",
  "let s='';async function* g(){try{yield 1;yield 2}finally{await 3;s+='c'}}for await(let x of g()){s+=x;break}return s",
  "async function* f(){for await(let x of [1,Promise.resolve(2)])yield x+1}let a=[];for await(let x of f())a.push(x);return a.join()",
  "let o={async *f(){yield this.x},x:5};return (await o.f().next()).value",
  "let f=async function*(){},i=f(),p=Object.getPrototypeOf(Object.getPrototypeOf(i));return [f.name,f.length,f.constructor.name,f.prototype===Object.getPrototypeOf(i),p.constructor===Object.getPrototypeOf(f),i[Symbol.asyncIterator]()===i].join()",
  "let f=async function*(){},i=f();return Object.prototype.toString.call(f)+Object.prototype.toString.call(i)",
  "let f=async function*(){};return new f()",
  "async function* f(){};let p=f().next.call({});try{await p}catch(e){return (p instanceof Promise)&&(e instanceof TypeError)}",
  "async function* f(){};let it=f();return JSON.stringify(await Promise.allSettled([it.return(Promise.reject(7)),it.next(),it.throw(5),it.return(1)]))",
  "async function* f(){await 0;yield 1;yield 2;return 5}let i=f();return JSON.stringify(await Promise.all([i.next(),i.return(Promise.resolve(6)),i.next(),i.return(8)]))",
]);

compareAsync('heap async delegation awaits iterator results and forwards completions', [
  "async function* f(){let v=yield* [1,Promise.resolve(2)];return v}let i=f();return JSON.stringify(await Promise.all([i.next(),i.next(),i.next()]))",
  "async function* g(){let v=yield 1;yield v;return 5}async function* f(){return (yield* g())+1}let i=f();return JSON.stringify(await Promise.all([i.next(),i.next(8),i.next()]))",
  "function* g(){let v=yield 1;yield v;return 5}async function* f(){return (yield* g())+1}let i=f();return JSON.stringify(await Promise.all([i.next(),i.next(8),i.next()]))",
  "async function* f(){return yield* [1,2]}let i=f();return JSON.stringify(await Promise.all([i.next(),i.return(Promise.resolve(8)),i.next()]))",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(v){s+=arguments.length+':'+v;return {value:++this.k,done:this.k===2}},k:0};async function* f(){return yield* xs}let i=f();await i.next(4);let r=await i.next(7);return s+'='+r.value",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(){return {}},async return(v){s+='r'+v;return {done:true,value:10}}};async function* f(){try{yield* xs}finally{s+='f'}}let i=f();await i.next();return (await i.return(5)).value+s",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {value:5}},return(v){return {done:false,value:v+1}}};async function* f(){yield* xs}let i=f();await i.next();return JSON.stringify([await i.return(7),await i.next()])",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},throw(v){return {value:v+1,done:true}}};async function* f(){return 10+(yield* xs)}let i=f();await i.next();return (await i.throw(7)).value",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},throw(v){return {value:v+1}}};async function* f(){yield* xs}let i=f();await i.next();return JSON.stringify(await i.throw(7))",
  "let s='';let xs={[Symbol.asyncIterator](){return this},next(){return {}},async return(){s+=arguments.length;await 0;s+='c';return {}}};async function* f(){yield* xs}let i=f();await i.next();try{await i.throw(7)}catch(e){return s+(e instanceof TypeError)}",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}},return(){return Promise.reject(3)}};async function* f(){yield* xs}let i=f();await i.next();try{await i.throw(7)}catch(e){return e}",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {}}};async function* f(){yield* xs}let i=f();await i.next();return (await i.return(123)).value",
  "let xs={[Symbol.asyncIterator](){return this},next(){return 2}};async function* f(){yield* xs}return await f().next()",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {get done(){throw 4}}}};async function* f(){try{yield* xs}catch(e){yield* [e]}}return (await f().next()).value",
  "let xs={[Symbol.asyncIterator](){return this},next(){let p=Promise.resolve({});Object.defineProperty(p,'constructor',{get(){throw 4}});return p}};async function* f(){try{yield* xs}catch(e){yield* [e]}}return (await f().next()).value",
  "let xs={[Symbol.asyncIterator](){return this},next(){return {value:Promise.resolve(8)}}};async function* f(){yield* xs}let x=(await f().next()).value;return (x instanceof Promise)+':'+await x",
  "let xs={[Symbol.iterator](){return this},next(){return {}},throw(e){return {value:Promise.resolve(e*2),done:true}}};async function* f(){return yield* xs}let i=f();await i.next();return (await i.throw(6)).value",
  "let xs={[Symbol.iterator](){return this},next(){return {}},return(x){return {done:true,value:Promise.resolve(x*2)}}};async function* f(){yield* xs}let i=f();await i.next();return (await i.return(6)).value",
  "let s='';function* inner(){try{yield 1}finally{s+='g'}}async function* f(){try{yield* inner()}finally{s+='f'}}let i=f();await i.next();await i.return();return s",
  "let xs={[Symbol.asyncIterator](){return this},next(){return Promise.reject(2)}};async function* f(){try{yield* xs}catch(e){return e}}return (await f().next()).value",
]);

compareAsync('heap async generator queues survive reentry and rejected returns', [
  "let log='';async function* f(){try{log+='s';yield 1;log+='y'}finally{log+='f'}}let i=f();let r=i.next();let s=i.return({then(resolve){log+='t';resolve(3)}});let t=i.next();log+='q';return log+'|'+JSON.stringify(await Promise.all([r,s,t]))+'|'+log",
  "async function* f(){try{yield 1}catch(e){yield 'e'+e}}let i=f();await i.next();let p=Promise.resolve(9);Object.defineProperty(p,'constructor',{get(){throw 4}});return JSON.stringify([await i.return(p),await i.next()])",
  "async function* f(){yield 1}let i=f();let p=Promise.resolve(9);Object.defineProperty(p,'constructor',{get(){throw 4}});return JSON.stringify(await Promise.allSettled([i.return(p),i.next(),i.return(7)]))",
  "async function* f(){yield 1}let i=f();await i.next();let p=i.return(new Promise(r=>Promise.resolve().then(()=>r(4))));return JSON.stringify(await Promise.allSettled([i.next(),i.throw(2),p]))",
  "let s='';async function* f(){try{yield 1}finally{s+='a';yield 2;s+='b';return 3}}let i=f();let a=await Promise.all([i.next(),i.return(8),i.next(),i.next()]);return s+JSON.stringify(a)",
  "let s='';let more;async function* f(){yield 1;yield 2;return 3}let i=f();Object.defineProperty(Object.prototype,'then',{configurable:true,get(){delete Object.prototype.then;more=i.next();s+='r'}});let r=await i.next();return s+JSON.stringify([r,await more,await i.next()])",
  "async function* f(){yield 1}let i=f();let o=Object.getPrototypeOf(Object.getPrototypeOf(i));return [o.next.length,o.throw.length,o.return.length,Object.prototype.toString.call(Object.getPrototypeOf(o)),Object.getPrototypeOf(o)[Symbol.asyncIterator].call(34)].join()",
  "let seen=0;async function* f(){try{yield 1;return 9}finally{seen++}}let i=f();let p=i.next();let q=i.throw(5).catch(x=>x);return (await p).value+await q+seen",
  "async function* f(){for(let n=0;n<20;n++)yield n}let i=f(),a=[];for(let j=0;j<30;j++)a.push(i.next());let r=await Promise.all(a);return r.map(x=>x.done?'d':x.value).join()",
  "async function* f(){try{yield 1}finally{await 0;throw 9}}let i=f();return JSON.stringify(await Promise.allSettled([i.next(),i.return(4),i.next(),i.throw(5),i.return(6)]))",
  "let o={x:4,async *g(){yield this.x;yield arguments[0]}};let i=o.g(8);return (await i.next()).value+(await i.next()).value",
  "let o={async *g(){yield 1}};let i=o.g();return JSON.stringify(await Promise.allSettled([i.next(),i.return(Promise.reject(7)),i.return(9)]))",
]);

test('heap private balances preserve aliasing and partial writes across a caught error', async t => {
  const js = await import('../examples/javascript/transfer.js');
  const source = readFileSync(new URL('../examples/javascript/transfer.js', import.meta.url), 'utf8');
  let checks = translateJavaScript(source, ['--heap', '--namespace', 'Transfer']) +
    '\nopen Leaner.Source.Heap\n';
  for (const [left, right, amount] of [
    [10n, 15n, 3n], [-1n, 0n, -6n], [0n, 0n, 0n], [2n ** 129n, -5n, 3n ** 45n],
  ]) {
    for (const [name, args] of [
      ['totalAfterTransfer', [left, right, amount]],
      ['selfTransfer', [left, amount]],
      ['failedTransfer', [left, amount]],
      ['checkedTransfer', [left, amount]],
    ]) {
      const want = scalar(js[name](...args));
      checks += '#guard observe 600 (Transfer.' + name + ' [' + args.map(scalar) +
        ']) == .returned (.prim ' + want + ')\n';
    }
  }
  verify(t, checks);
});

test('heap top-level await completes initialization before export lookup', t => {
  const source = `
    let total = 0n;
    const xs = [1n, Promise.resolve(2n), {then(ok){ok(4n)}}];
    for await (const x of xs) total += x;
    try { await Promise.reject(8n) } catch(e) { total += e }
    export let value = total;
    export function read(){return value}
    value += await 16n;
  `;
  const code = translate(source);
  assert.match(code, /asyncMain := true/);
  assert.doesNotMatch(translate('export async function f(){await 1}'), /asyncMain := true/);
  verify(t, code + `
open Leaner.Source.Heap
#guard observe 8000 (Generated.read []) == .returned (.prim (.bigint 31))
#guard observe 8000 (readExport Generated.ts_program "value") == .returned (.prim (.bigint 31))
`);
  for (const [expr, outcome] of [
    ['Promise.reject(5n)', '.threw (.prim (.bigint 5)) none'],
    ['new Promise(()=>{})', '.blocked "pending Promise without scheduled jobs"'],
  ]) {
    verify(t, translate('export function read(){return 1n} await ' + expr) + `
open Leaner.Source.Heap
#guard observe 2000 (Generated.read []) == ${outcome}
`);
  }
});

function linkedFixture(t, files, namespace) {
  const dir = mkdtempSync(join(tmpdir(), 'leaner-graph-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const inputs = [];
  for (const [name, source] of Object.entries(files)) {
    const path = join(dir, name);
    mkdirSync(dirname(path), { recursive: true });
    writeFileSync(path, source);
    if (name !== 'main.mjs') inputs.push('--module', name + '=' + path);
  }
  const entry = join(dir, 'main.mjs');
  const result = spawnSync(cli, ['--heap', '--namespace', namespace, entry, ...inputs],
    { encoding: 'utf8', timeout: 60_000 });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(result.stderr, '');
  return { url: pathToFileURL(entry).href, code: result.stdout };
}

// Each graph gets fresh paths for Node and its own Lean program and heap.
// Only the checked-in fixtures below may run as host modules.
function compareModules(label, graphs, awaitExport = false) {
  test(label, async t => {
    let programs = '', checks = '';
    for (const [i, graph] of graphs.entries()) {
      const ns = 'Graph' + i;
      const { url, code } = linkedFixture(t, graph, ns);
      programs += code.replace(/^import Leaner\.Source\.Heap\n/, '') + '\n';
      const state = awaitExport
        ? '(awaitEntry ' + ns + '.ts_program "read" [])' : '(' + ns + '.read [])';
      const fixture = await import(url);
      const want = await fixture.read();
      checks += '#eval checkCase ' + i + ' ' + state + ' (.ok ' + scalar(want) + ')\n';
    }
    const log = verify(t, 'import Leaner.Source.Heap\n' + programs + harness + checks);
    if (log != null) assert.equal(log.trim(), '');
  });
}

compareModules('heap top-level await orders sibling, diamond and cyclic module graphs', [
  {
    "main.mjs": "import {x} from './a.mjs';export const read=()=>x*2n;",
    "a.mjs": "export const x=await Promise.resolve(3n);",
  },
  {
    "main.mjs": "import {x} from './a.mjs';export const result = await x;export const read=()=>result;",
    "a.mjs": "export let x=1n;for await (let v of [2n,3n]) x+=v;",
  },
  {
    "main.mjs": "import './a.mjs';import './b.mjs';import {log} from './log.mjs';log.push('m');export const read=()=>log.join('');",
    "log.mjs": "export const log=[];",
    "a.mjs": "import {log} from './log.mjs';log.push('a');await 0;log.push('A');",
    "b.mjs": "import {log} from './log.mjs';log.push('b');await 0;log.push('B');",
  },
  {
    "main.mjs": "import './a.mjs';import './b.mjs';import {log} from './log.mjs';log.push('m');export const read=()=>log.join('');",
    "log.mjs": "export const log=[];",
    "a.mjs": "import {log} from './log.mjs';import './c.mjs';log.push('a');await 0;log.push('A');",
    "b.mjs": "import {log} from './log.mjs';import './c.mjs';log.push('b');",
    "c.mjs": "import {log} from './log.mjs';log.push('c');await 0;log.push('C');",
  },
  {
    "main.mjs": "import './a.mjs';import './b.mjs';import {log} from './log.mjs';log.push('m');export const read=()=>log.join('');",
    "log.mjs": "export const log=[];",
    "a.mjs": "import {log} from './log.mjs';import './c.mjs';log.push('a');",
    "b.mjs": "import {log} from './log.mjs';log.push('b');await 0;log.push('B');",
    "c.mjs": "import {log} from './log.mjs';log.push('c');await 0;log.push('C');",
  },
  {
    "main.mjs": "import {b} from './b.mjs';export function a(){return 3n}export function read(){return b}",
    "b.mjs": "import {a} from './main.mjs';export const b=await a();",
  },
  {
    "main.mjs": "import {x} from './a.mjs';import {y} from './b.mjs';export const read=()=>x+y;",
    "a.mjs": "import {y} from './b.mjs';export const x=await (y+1n);",
    "b.mjs": "import './a.mjs';export const y=await 2n;",
  },
  {
    "main.mjs": "import './a.mjs';import './d.mjs';import {log} from './log.mjs';export const read=()=>log.join('');",
    "a.mjs": "import './b.mjs';import {log} from './log.mjs';log.push('a');await 0;log.push('A');",
    "b.mjs": "import './a.mjs';import {log} from './log.mjs';log.push('b');",
    "d.mjs": "import './b.mjs';import {log} from './log.mjs';log.push('d');",
    "log.mjs": "export const log=[];",
  },
  {
    "main.mjs": "import './a.mjs';import './b.mjs';import {log} from './log.mjs';export const read=()=>log.join('');",
    "log.mjs": "export const log=[];export let go;export const ready=new Promise(r=>go=r);",
    "a.mjs": "import {log,ready} from './log.mjs';log.push('a');await ready;log.push('A');",
    "b.mjs": "import {go,log} from './log.mjs';log.push('b');go();",
  },
  {
    "main.mjs": "import * as left from './a.mjs';import * as right from './a.mjs';export const read=()=>[left===right,left.x,right.x].join()",
    "a.mjs": "export let x=0;await 0;x++;",
  },
  {
    "main.mjs": "import {n} from './a.mjs';export const read=()=>n;",
    "a.mjs": "export let n=1;try{await Promise.reject(3)}catch(e){n+=e}finally{await 0;n*=2}",
  },
  {
    "main.mjs": "import {foo} from './a.mjs';export const read=()=>foo;",
    "a.mjs": "export {default as foo} from './b.mjs'",
    "b.mjs": "export default await ('abc'+'def')",
  },
]);

test('heap linked initialization propagates rejection, TDZ and suspended dependency states', t => {
  const thrown = '.threw (.prim (.bigint 17)) none';
  const pending = '.blocked "pending top-level await without scheduled jobs"';
  const graphs = [
    ['await Promise.reject(17n)', '', thrown],
    ['throw 17n', 'await 0', thrown],
    ['await 0; throw 17n', 'await 0', thrown],
    ['await new Promise(()=>{})', '', pending],
    ['await new Promise(()=>{})', 'await Promise.reject(17n)', thrown],
    ['import {a} from "./main.mjs";await a', '', 'ReferenceError'],
  ];
  let programs = '', checks = '';
  for (const [i, [body, peer, outcome]] of graphs.entries()) {
    const ns = 'Negative' + i;
    const { code } = linkedFixture(t, {
      'main.mjs': 'import "./dep.mjs";import "./peer.mjs";export const a=1;export function read(){return 2}',
      'dep.mjs': body, 'peer.mjs': peer,
    }, ns);
    programs += code.replace(/^import Leaner\.Source\.Heap\n/, '') + '\n';
    const state = 'observe 12000 (' + ns + '.read [])';
    checks += outcome === 'ReferenceError'
      ? '#guard (match ' + state + ' with | .threw _ (some "ReferenceError") => true | _ => false)\n'
      : '#guard ' + state + ' == ' + outcome + '\n';
  }
  verify(t, 'import Leaner.Source.Heap\n' + programs + '\nopen Leaner.Source.Heap\n' + checks);
});

compare('heap weak references, registration identity and weak key validation match Node', [
  "let a=Object.freeze({});let x=new WeakRef(a);return x.deref()===a&&Object.freeze(x).deref()===a",
  "let a=Symbol('a'),r=new WeakRef(a);return r.deref()===a",
  "return new WeakRef(Symbol.for('a'))",
  "return new WeakRef(null)",
  "return WeakRef({})",
  "return WeakRef.prototype.deref.call({})",
  "let a={},r=new WeakRef(a);return new Proxy(r,{}).deref()",
  "class R extends WeakRef{};let a=()=>1,r=new R(a);return r.deref()===a&&r instanceof R",
  "let r=new FinalizationRegistry(()=>{}),t={},a={},b={};r.register(a,1,t);r.register(b,2,t);r.register(a,3,t);return r.unregister(t)&&!r.unregister(t)",
  "let r=new FinalizationRegistry(()=>{}),t=Symbol();r.register({},1,t);return r.unregister(t)",
  "let r=new FinalizationRegistry(()=>{});return r.unregister(1)",
  "let r=new FinalizationRegistry(()=>{}),a={};return r.register(a,a)",
  "let r=new FinalizationRegistry(()=>{});return r.register({},1,Symbol.for('x'))",
  "let r=new FinalizationRegistry(()=>{});return r.register(Symbol.for('x'),1)",
  "return new FinalizationRegistry(1)",
  "let r=Object.freeze(new FinalizationRegistry(()=>{}));let k={};r.register(k,1,k);return r.unregister(k)",
  "let r=new FinalizationRegistry(()=>{});let k={};r.register({},k);return r.unregister(k)",
  "let a={},ref=new WeakRef(a),r=new FinalizationRegistry(()=>{});return [ref,r].map(x=>Object.prototype.toString.call(x)).join()",
  "let r=new FinalizationRegistry(()=>{});let k={};r.register({},k,k);return r.unregister(k)",
  "let k={},r=new WeakRef(k),m=new WeakMap([[k,3]]),s=new WeakSet([k]);return m.get(r.deref())+Number(s.has(r.deref()))",
]);

test('the weak reference model retains targets across jobs and uses the 2025 descriptor', t => {
  verify(t, translate(`
    export async function read(){
      let called=false;
      let registry=new FinalizationRegistry(()=>{called=true});
      let key={value:7};
      let ref=new WeakRef(key);
      registry.register(key,0);
      key=null;
      await 0;
      return called?0:ref.deref().value;
    }
    export function descriptor(){
      let d=Object.getOwnPropertyDescriptor(WeakRef.prototype,'constructor');
      return d.value===WeakRef && !d.writable && !d.enumerable && d.configurable;
    }
  `) + `
open Leaner.Source.Heap
#guard observe 5000 (awaitEntry Generated.ts_program "read" []) == .returned (.nat 7)
#guard observe 5000 (Generated.descriptor []) == .returned (.bool true)
`);
});

compareModules('heap dynamic imports resolve lazily, share namespaces and await dependencies', [
  {
    "main.mjs": "export async function read(){return (await import('./a.mjs')).x}",
    "a.mjs": "export const x=8;",
  },
  {
    "main.mjs": "export async function read(){ const a=import('./a.mjs'),b=import('./a.mjs'); const [m,n]=await Promise.all([a,b]);return a!==b&&m===n&&m===await import('./a.mjs')&&m.s===n.s; }",
    "a.mjs": "export const s=await Symbol();",
  },
  {
    "main.mjs": "export async function read(){ const n=await import('./a.mjs');return n.add()+n.x; }",
    "a.mjs": "export let x=1n;export function add(){return ++x}",
  },
  {
    "main.mjs": "import * as ns from './a.mjs';export async function read(){ const n=await import('./a.mjs');return n===ns&&ns.default===n.default; }",
    "a.mjs": "export default {y:7};",
  },
  {
    "main.mjs": "export async function read(){const {go}=await import('./sub/a.mjs');return go('b.mjs')}",
    "sub/a.mjs": "export async function go(name){return (await import('../'+name)).default}",
    "b.mjs": "export {f as default} from './sub/c.mjs';",
    "sub/c.mjs": "export const f=10n;",
    "other.mjs": "throw new Error('should not be loaded')",
  },
  {
    "main.mjs": "export async function read(){let e;try{await import('./bad.mjs')}catch(x){e=x}try{await import('./bad.mjs')}catch(x){return x===e&&e.value===3}}",
    "bad.mjs": "await 0; throw {value:3}",
  },
  {
    "main.mjs": "export async function read(){const l=await Promise.allSettled([import('./bad.mjs'),import('./bad.mjs')]);return l[0].reason===l[1].reason&&l[0].reason.value===2n}",
    "bad.mjs": "import './bad2.mjs';",
    "bad2.mjs": "throw {value:2n}",
  },
  {
    "main.mjs": "export async function read(){return await import('./then.mjs')}",
    "then.mjs": "export function then(resolve){resolve(3n)}",
  },
  {
    "main.mjs": "export let n=0; export function bump(){return ++n} export async function read(){let x=n;const {a}=await import('./a.mjs');const b=await import('./a.mjs');return ''+x+a+b.a+n;}",
    "a.mjs": "import {bump} from './main.mjs'; export const a=bump();",
  },
  {
    "main.mjs": "const {default:n}=await import('./a.mjs');export function read(){return n}",
    "a.mjs": "export default await 8;",
  },
  {
    "main.mjs": "export async function read(){const {v}=await import('./a.mjs');return v}",
    "a.mjs": "import {b} from './b.mjs';export const v=await b(); export function left(){return 4}",
    "b.mjs": "import {left} from './a.mjs';export function b(){return left()+1}",
  },
  {
    "main.mjs": "export async function read(){try{await import(Symbol())}catch(e){return e.name}}",
    "other.mjs": "throw 5",
  },
  {
    "main.mjs": "export async function read(){let log='';let v={toString(){log+='s';return './a.mjs'}};let p=import(v,(log+='o',{get with(){log+='w';return {}}}));log+='p';return log+(await p).x}",
    "a.mjs": "export const x='a';",
  },
  {
    "main.mjs": "export async function read(){let log='';let p;try{p=import({toString(){throw 4}});log+='p';await p}catch(e){return log+e}}",
    "other.mjs": "",
  },
  {
    "main.mjs": "export async function read(){let log='';try{let p=import('./a.mjs',(()=>{throw 8})());log+='p';await p}catch(e){return log+e}}",
    "a.mjs": "",
  },
  {
    "main.mjs": "export async function read(){let log='';try{let p=import('./a.mjs',{get with(){throw 9}});log+='p';await p}catch(e){return log+e}}",
    "a.mjs": "",
  },
], true);

compareModules('heap JSON modules preserve data and identity across static and dynamic imports', [
  {
    "main.mjs": "import data from './d.json' with {type:'json'}; export function read(){return data.x[1]}",
    "d.json": "{\"x\":[1,42]}",
  },
  {
    "main.mjs": "import * as ns from './d.json' with {'type':'json'}; export function read(){return Object.keys(ns).join()+'='+ns.default}",
    "d.json": "\"abc\"",
  },
  {
    "main.mjs": "import value from './d.json' with {type:'json'};export async function read(){value.p=8;let r=(await import('./d.json',{with:{type:'json'}}));return value===r.default&&r.default.p===8&&value.__proto__.p===2&&({}).p===undefined}",
    "d.json": "{\"__proto__\":{\"p\":2},\"p\":3}",
  },
  {
    "main.mjs": "import {data} from './other.mjs';export function read(){return data[1]===null&&Object.is(data[0],-0)}",
    "other.mjs": "export {default as data} from './x.json' with {type:'json'};",
    "x.json": "[-0,null]",
  },
  {
    "main.mjs": "export async function read(){const d=await import('./x.json',{with:{type:'json'}});return d.default.a}",
    "x.json": "{\"a\":12,\"a\":19}",
  },
  {
    "main.mjs": "export async function read(){const fn=JSON.parse;JSON.parse=()=>7;try{return (await import('./x.json',{with:{type:'json'}})).default}finally{JSON.parse=fn}}",
    "x.json": "5",
  },
  {
    "main.mjs": "export async function read(){try{await import('./x.json')}catch(e){return e.name}}",
    "x.json": "[true]",
  },
  {
    "main.mjs": "export async function read(){try{await import('./x.mjs',{with:{type:'json'}})}catch(e){return e.name}}",
    "x.mjs": "export default 8;",
  },
  {
    "main.mjs": "export async function read(){try{await import('./x.json',{with:{type:'json'}})}catch(e){return e.name}}",
    "x.json": "[1,]",
  },
  {
    "main.mjs": "export async function read(){const path='./x.json';return (await import(path,{with:Object.defineProperty({type:'json'},'key',{value:1})})).default[0]}",
    "x.json": "[\"\\ud800\",\"𠮷\"]",
  },
], true);

compareModules('heap dynamic imports detect parse and binding errors before evaluating siblings', [
  {
    "main.mjs": "export async function read(){try{await import('./x.mjs')}catch(e){return e.name}}",
    "x.mjs": "export const if = 1;",
  },
  {
    "main.mjs": "export async function read(){try{await import('./x.mjs')}catch(e){return e.name}}",
    "x.mjs": "import {y} from './y.mjs';",
    "y.mjs": "export const z=2;",
  },
  {
    "main.mjs": "export async function read(){try{await import('./x.mjs')}catch(e){return e.name}}",
    "x.mjs": "export {y} from './y.mjs';",
    "y.mjs": "export const z=2;",
  },
  {
    "main.mjs": "export let n=0;export const mark=()=>n++;export async function read(){try{await import('./x.mjs')}catch(e){return e.name+n}}",
    "x.mjs": "import './side.mjs'; import './y.json' with {type:'json'};",
    "side.mjs": "import {mark} from './main.mjs';mark();",
    "y.json": "[1,]",
  },
  {
    "main.mjs": "export async function read(){const path='./ok.mjs';return (await import(path)).v}",
    "ok.mjs": "export let v=15;",
    "bad.mjs": "if",
    "b.mjs": "import 'not-present'",
  },
  {
    "main.mjs": "export async function read(){const path='./ok.mjs';return (await import(path)).v}",
    "ok.mjs": "export let v=32;",
    "a.mjs": "export * from './junk.mjs'",
    "junk.mjs": "export {x} from './y.mjs';",
    "y.mjs": "export const z=1;",
  },
  {
    "main.mjs": "export async function read(){let log='';try{let p=import('./x.mjs',{with:{get a(){log+='a';return 0},get b(){log+='b';throw 9}}});log+='p';await p}catch(e){return log+e}}",
    "x.mjs": "",
  },
], true);

test('heap dynamic imports stay inside the supplied logical root', t => {
  const source = `
    export const val = 9n;
    export async function self(){return (await import('././main.js')).val}
    export async function denied(name){try{await import(name)}catch(e){return e instanceof TypeError}}
    export async function attrs(){let log='';try{const p=import('./main.js',{with:{
      get a(){log+='a';return 1},get b(){log+='b';throw 9}
    }});log+='p';await p}catch(e){return log+e}}
  `;
  const names = ['../main.js','./x.mjs','./main.js?x','node:fs','/main.js',
    './%6dain.js','././../main.js','./main.js#x','https://example.invalid'];
  const checks = names.map((name, i) =>
    '#eval checkCase ' + i + ' (awaitEntry Generated.ts_program "denied" [' + scalar(name) +
    ']) (.ok (.bool true))\n').join('');
  const log = verify(t, translate(source) + harness + checks + `
#eval checkCase 10 (awaitEntry Generated.ts_program "self" []) (.ok (.bigint 9))
#eval checkCase 11 (awaitEntry Generated.ts_program "attrs" []) (.ok ${scalar('abp9')})
`);
  if (log != null) assert.equal(log.trim(), '');
  verify(t, translate("await import('./main.js');export const f=()=>5") + `
open Leaner.Source.Heap
#guard observe 12000 (Generated.f []) == .blocked "pending top-level await without scheduled jobs"
`);
});

compareAsync('heap Array.fromAsync preserves iterator priority, values, constructors and job order', [
  "return Array.fromAsync.name+':'+Array.fromAsync.length+':'+Object.keys(Array).includes('fromAsync')",
  "let a=await Array.fromAsync([4,Promise.resolve(2),8],async(x,i)=>x+i);return a.join()",
  "let a=await Array.fromAsync('a𐌂b');return a.length+'|'+a.join()",
  "let a=await Array.fromAsync({0:Promise.resolve(4),length:2},function(x,i){return this.y+(x??i)}, {y:3});return a.join()",
  "let a=await Array.fromAsync(new Set([1n,2n,1n]));return a[0]+a[1]",
  "async function* g(){yield 2n; yield await Promise.resolve(3n)}return (await Array.fromAsync(g(),v=>v*3n)).join()",
  "let i=0,obj={[Symbol.asyncIterator](){return this},get [Symbol.iterator](){throw 5},next(){return {done:i++>0,value:Promise.resolve(2)}}};return (await Array.fromAsync(obj))[0] instanceof Promise",
  "let i=0,obj={[Symbol.asyncIterator](){return this},next(){return {done:i++>0,value:Promise.resolve(2)}}};return (await Array.fromAsync(obj,x=>x instanceof Promise))[0]",
  "let log='';const p=Array.fromAsync({get 0(){log+='a';return 1}, get 1(){log+='b';return 2},length:2},async x=>{log+='m'+x;await 0;log+='d'+x;return x});log+='s';await p;return log",
  "class C extends Array{};const a=await C.fromAsync([1,2,3]);return a instanceof C&&a.length===3",
  "function C(n){this.n=arguments.length+':'+n};let a=await Array.fromAsync.call(C,{length:2,1:'x'});return a.n+'-'+a[1]+'-'+a.length",
  "function C(n){this.n=arguments.length};let a=await Array.fromAsync.call(C,['a','b']);return a.n+'-'+a[0]+'-'+a.length",
  "const a=await Array.fromAsync.call(()=>0,[1]);return Array.isArray(a)",
  "const f=Array.fromAsync.call(null,[1],null);return f instanceof Promise&&await f.then(()=>false,e=>e instanceof TypeError)",
  "let s='';const p=Array.fromAsync({get [Symbol.asyncIterator](){s+='x';throw 2}});s+='y';return s+await p.catch(x=>x)",
  "let s='';async function* values(){try{yield 'a';yield 'b'}finally{s+='f'}}try{await Array.fromAsync(values(),async x=>{s+=x;throw 5})}catch(e){return s+e}",
  "let r=await Array.fromAsync([{then(ok){ok(2)}},3],(x,i)=>Array.fromAsync([x+i]));return r.flat().join()",
  "try{await Array.fromAsync({0:Promise.reject(4n),length:1})}catch(e){return e}",
  "let r=await Array.fromAsync([,undefined]);return Object.keys(r).join()",
]);

// ECMA-262 2026 §§23.1.2.2 and 7.4.14. Node 22 differs or hangs on
// these producer errors and rejected cleanup paths. Keep them independent.
test('heap Array.fromAsync distinguishes producer failure and consumer cleanup', t => {
  const cases = [
    ["let log='';const src={[Symbol.iterator](){return this},get next(){log+='n';return ()=>({done:true})}};await Array.fromAsync(src);return log","n"],
    ["let log='';const src={[Symbol.asyncIterator](){return this},next(){throw 'e'},return(){log+='r';return {}}};try{await Array.fromAsync(src)}catch(e){return log+e}","e"],
    ["let log='';const src={[Symbol.asyncIterator](){return this},next(){return {done:false}},async return(){log+='r';await 0;log+='d';throw 4}};try{await Array.fromAsync(src,()=>{throw 3})}catch(e){return log+e}","rd3"],
    ["let log='';const src={[Symbol.asyncIterator](){return this},next(){return {done:false}},get return(){log+='r';throw 4}};try{await Array.fromAsync(src,()=>{throw 3})}catch(e){return log+e}","r3"],
    ["let log='';const src={[Symbol.asyncIterator](){return this},next(){return {done:true}},return(){log+='r';return {}}};function C(){return Object.freeze({})}try{await Array.fromAsync.call(C,src)}catch(e){return log+e.name}","TypeError"],
  ];
  const source = cases.map(([body], i) =>
    'export async function run' + i + '(){' + body + '}\n').join('');
  const checks = cases.map(([, want], i) =>
    '#eval checkCase ' + i + ' (awaitEntry Generated.ts_program "run' + i + '" []) (.ok ' +
    scalar(want) + ')\n').join('');
  const log = verify(t, translate(source) + harness + checks);
  if (log != null) assert.equal(log.trim(), '');
});

// DONT_CONTEXTIFY uses the realm's ordinary global object. A contextified
// sandbox reports different descriptors for top-level var declarations.
function compareScripts(label, sources) {
  test(label, t => {
    let programs = '', checks = '';
    for (const [i, source] of sources.entries()) {
      const ns = 'Script' + i;
      const code = translateJavaScript(source, ['--script', '--namespace', ns]);
      programs += code.replace(/^import Leaner\.Source\.Heap\n/, '') + '\n';
      let want;
      try {
        const value = runInNewContext(source, constants.DONT_CONTEXTIFY, { timeout: 2000 });
        want = '(.ok ' + scalar(value) + ')';
      } catch (error) {
        assert.match(error.name, /^(Type|Syntax|URI|Reference|Range)?Error$/);
        want = '(.error "' + error.name + '")';
      }
      checks += '#eval checkCase ' + i + ' ' + ns + '.ts_init ' + want + '\n';
    }
    const log = verify(t, 'import Leaner.Source.Heap\n' + programs + harness + checks);
    if (log != null) assert.equal(log.trim(), '', log + '\n' + sources.join('\n'));
  });
}

compareScripts('heap script globals, object declarations and strict directives match Node', [
  "this===globalThis && this.Reflect===Reflect",
  "'use strict';this===globalThis && (function(){return this})()===undefined",
  "var x=1;let y=3;const z=4;class C{};this.x+=5;[x,y,z,'y' in this,'z' in this,'C' in this].join()",
  "var a=4;function f(){return a};const d=Object.getOwnPropertyDescriptor(globalThis,'a');[d.value,d.writable,d.configurable,d.enumerable,delete a,delete this.a,f===globalThis.f].join()",
  "var n=3;function n(){return 8} typeof n+'-'+this.n",
  "typeof x+':'+typeof f;var x;function f(){return 2}",
  "function f(){return 1}function f(){return 2}f()",
  "var Object; var undefined=1;var NaN=3;[Object.is(undefined,void 0),Number.isNaN(NaN)].join()",
  "let undefined=3;undefined",
  "sloppy=7;var out=Object.getOwnPropertyDescriptor(this,'sloppy');out.configurable&&delete sloppy&&typeof sloppy==='undefined'",
  "'use strict'; missing=3",
  "var x=1;[delete x,delete y, delete undefined].join()",
  "var foo=2n; this.foo=8n; (function(){return foo})()",
  "const get=()=>this;get()===this",
  "var x=1;let y=2;Object.keys(globalThis).includes('x')&&!Object.keys(globalThis).includes('y')",
]);

test('heap script global declaration failure uses the specified error kind', t => {
  // GlobalDeclarationInstantiation (ES2025 §16.1.7).
  // Node 22 vm reports SyntaxError for this declaration.
  const code = translateJavaScript('function Infinity(){}; Infinity', ['--script']);
  const log = verify(t, code + harness + '#eval checkCase 0 Generated.ts_init (.error "TypeError")\n');
  if (log != null) assert.equal(log.trim(), '');
});

compareScripts('heap script this conversion and sloppy property writes match Node', [
  "function f(){return this} f()===globalThis && f.call(null)===globalThis",
  "function f(){'use strict';return this} f()===undefined&&f.call(null)===null&&f.call(3)===3",
  "function f(){return Object.prototype.toString.call(this)} [f.call(1), f.call(''),f.call(false),f.call(5n),f.call(Symbol())].join()",
  "function f(){return (()=>this)()} f.call(3) instanceof Number",
  "function f(){'foo';'use strict';return (()=>this)()} f.call(5)===5",
  "function f(){'use\\x20strict';return this} f()===globalThis",
  "function f(){var x=0;'use strict';return this} f()===globalThis",
  "var m=({f(){return this}}).f;m()===globalThis",
  "class C{m(){return this} static {this.s= function(){return this}}}var m=C.prototype.m;var s=C.s;m()===undefined&&s()===undefined",
  "const f=function me(){me=2;return me===f};f()",
  "const f=function me(){'use strict';me=2;return me===f};f()",
  "var x={};Object.freeze(x);[x.a=2,x.a,delete x.a].join()",
  "var x={a:1};Object.freeze(x);[x.a+=2,x.a,delete x.a].join()",
  "var x=Object.freeze({a:1});function strict(){'use strict';x.a=2}strict()",
  "var y='abc';y.a=2;delete y[0]",
  "var o=new Proxy({},{set(){return false},deleteProperty(){return false}});[o.x=5,delete o.y].join()",
  "var o={set x(v){throw new RangeError()}};o.x=5",
  "const x=3;x=2",
]);

compareScripts('heap script mapped arguments, duplicate parameters and escaped scopes match Node', [
  "function f(a,b){a=5;arguments[1]=6;return a+arguments[0]+b} f(1,2)",
  "function f(a,b){'use strict';a=5;arguments[1]=6;return a+arguments[0]+b} f(1,2)",
  "function f(a=0,b){a=5;arguments[1]=6;return a+arguments[0]+b} f(1,2)",
  "function f({a}){a=2;return arguments[0].a}f({a:4})",
  "function f(a,a){a=4;return arguments[0]+arguments[1]}f(2,3)",
  "function f(a,a){a=4;return arguments[0]}f(2)",
  "function f(a,a){return a}f(2)",
  "function f(a){const g=()=>a;return [arguments,g]};const [x,g]=f(1);x[0]=6;g()",
  "function f(a){return [...arguments,arguments.callee===f,Object.prototype.toString.call(arguments)].join()}f(1,2,3)",
  "function f(a){delete arguments[0];a+=3;arguments[0]=9;return a} f(1)",
  "function f(a){Object.defineProperty(arguments,'0',{value:4,writable:false});a=10;return arguments[0]+a}f(2)",
  "function f(a){arguments[0]=4;return Object.getOwnPropertyDescriptor(arguments,'0').value===a} f(2)",
  "function f(arguments){return arguments} f(5)",
  "function f(a){return (()=>arguments[0])()}f(8)",
  "function f(a){'use strict';return arguments.callee}f(9)",
  "function f(a){return new Proxy(arguments,{})[0]}f(3)",
  "function f(a){var arguments;return arguments[0]} f(6)",
  "function f(...rest){return arguments.callee}f(0)",
]);

compareScripts('heap script with environments resolve properties and receivers across effects', [
  "let x=1,o={x:5};with(o){x+=2};x+':'+o.x",
  "var x=1,o={x:5,[Symbol.unscopables]:{x:true}};with(o){x+=2};x+':'+o.x",
  "var x=1,f;const o={x:7};with(o){f=()=>x}o.x=9;f()",
  "var x=1;var o={x:2};with(o){var x=3};x+':'+o.x",
  "var x=1,o={x:3,f(){return this.x}};with(o){f()}",
  "var o={x:3,f(){'use strict';return this.x}};with(o){f?.()}",
  "var o={x:3,t(){return this.x}};with(o){t`hi`}",
  "var x=2,o={x:1};with(o){[x++,++x,x&&=8,x??=10,delete x,x].join()}",
  "var x=2,o={x:8};with(o){let x=6; x++};[x,o.x].join()",
  "with(null){}",
  "var x=2,o={x:1};with(o){[x=5]=[undefined]};x+':'+o.x",
  "var x=1,o={x:4};with(o){({a:x}={a:9})};x+':'+o.x",
  "var values=40;with([]){values+2}",
  "var o={get [Symbol.unscopables](){throw new Error('sentinel')},x:2};with(o){x}",
  "var o={x:3},f;with(o){f=function(){'use strict';return x}}f()",
]);

compareScripts('heap script statement completion survives loops, finally and abrupt exits', [
  "12;var n;",
  "'unrelated';'use strict';",
  "4;{}",
  "4;if(false){3}",
  "4;if(true){}",
  "var x=2;{x+=3;x*2}",
  "4;while(false){}",
  "for(var i=0;i<3;i++)i+4;",
  "4;try{5}finally{6}",
  "try{3;throw 2}catch(e){e+5}finally{9}",
  "try{4;throw 5}catch(e){}",
  "5;switch(0){case 1:3;break;}",
  "switch(1){case 1:9;case 2:break;}",
  "4;with({}){}",
  "var x=1; for(var i=(x=3) in {}){};x",
  "let log='';outer:for(let i of [1,2]){try{log+=i;continue outer}finally{log+='f'}}log",
]);

// ECMA-262 §§13.15.2 and 9.1.1.2.5. Save the LHS reference before
// evaluating the RHS, then run SetMutableBinding on that same environment.
// Node 22 and Duktape 2.7 repeat name resolution in the first three cases.
test('heap script assignments retain the binding base and observable HasProperty', t => {
  checkScripts(t, [
    ["var x=1,o={x:2};with(o){x=(delete o.x,3)} x+':'+o.x", '1:3'],
    ["var x=1,o={};with(o){x=(o.x=4,2)}x+':'+o.x", '2:4'],
    ["var x=2,o={x:3};with(o){x+=(delete o.x,5)}x+':'+o.x", '2:8'],
    ["var x=1,o={x:2};with(o){(function(){'use strict';try{x=(delete o.x,3)}catch(e){return e.name}})()}", 'ReferenceError'],
    ["const o={x:2,get [Symbol.unscopables](){delete this.x;return null}};with(o){x=8}o.x", 8],
    [`var log='',env=new Proxy({x:0},{
        has(t,k){log+='h';return Reflect.has(t,k)},
        get(t,k,r){log+=typeof k==='symbol'?'u':'g';return Reflect.get(t,k,r)},
        set(t,k,v,r){log+='s';return Reflect.set(t,k,v,r)}
      });with(env){x+=1}log`, 'huhghs'],
  ]);
});

function checkScripts(t, cases) {
  let programs = '', checks = '';
  for (const [i, [source, value]] of cases.entries()) {
    const ns = 'Scope' + i;
    const code = translateJavaScript(source, ['--script', '--namespace', ns]);
    programs += code.replace(/^import Leaner\.Source\.Heap\n/, '') + '\n';
    checks += '#eval checkCase ' + i + ' ' + ns + '.ts_init (.ok ' + scalar(value) + ')\n';
  }
  const log = verify(t, 'import Leaner.Source.Heap\n' + programs + harness + checks);
  if (log != null) assert.equal(log.trim(), '');
}

// For changes across standard editions, use explicit expected observations.
// Each case runs with a fresh world, so intrinsic edits never leak.
function checkHeap(label, cases, async = false) {
  test(label, t => {
    const source = cases.map(([body], i) =>
      'export ' + (async ? 'async ' : '') + 'function run' + i + '(){' + body + '}\n').join('');
    const checks = cases.map(([, expected], i) => {
      const state = async
        ? '(awaitEntry Generated.ts_program "run' + i + '" [])' : '(Generated.run' + i + ' [])';
      const want = expected?.throws ? '(.error "' + expected.throws + '")' : '(.ok ' + scalar(expected) + ')';
      return '#eval checkCase ' + i + ' ' + state + ' ' + want + '\n';
    }).join('');
    const log = verify(t, translate(source) + harness + checks);
    if (log != null) assert.equal(log.trim(), '', log + '\n' + source);
  });
}

checkHeap('heap ES2026 String pattern methods dispatch custom hooks only on objects', [
  ["Object.defineProperty(Number.prototype,Symbol.match,{get(){throw 3}});return 'a1b1c'.match(1)[0]", "1"],
  ["String.prototype[Symbol.matchAll]=()=>3;return [...'aba'.matchAll('a')].length", 2],
  ["String.prototype[Symbol.replace]=()=>3;return 'aba'.replace('a','x')", "xba"],
  ["String.prototype[Symbol.replace]=()=>3;return 'aba'.replaceAll('a','x')", "xbx"],
  ["Boolean.prototype[Symbol.search]=()=>8;return 'false1'.search(false)", 0],
  ["BigInt.prototype[Symbol.split]=()=>3;return 'a1b'.split(1n).join()", "a,b"],
  ["Object.defineProperty(Symbol.prototype,Symbol.match,{get(){throw 3}});return 'abc'.match(Symbol())", {"throws":"TypeError"}],
  ["Number.prototype[Symbol.match]=function(s){return s+this.valueOf()};return 'xyz'.match(new Number(2))", "xyz2"],
  ["String.prototype[Symbol.split]=()=>3;return 'aba'.split(new String('a'))", 3],
  ["Object.defineProperty(Object.prototype,Symbol.search,{get(){throw 3}});return 'xyz'.search('y')", 1],
]);

checkHeap('heap ES2026 map insertion preserves presence, identity and reentrant mutations', [
  ["const m=new Map;return m.getOrInsert('key',8)+m.getOrInsert('key',4)+m.get('key')", 24],
  ["const m=new Map([[NaN,undefined]]);return m.getOrInsert(NaN,1)===undefined&&m.size===1", true],
  ["const m=new Map;let calls=0;const cb=k=>(calls++,k+1);return m.getOrInsertComputed(3,cb)+m.getOrInsertComputed(3,cb)+calls", 9],
  ["const m=new Map;const k={};let v=m.getOrInsertComputed(k,function(x){return this===undefined&&x===k&&arguments.length===1});return m.get(k)===v&&v", true],
  ["const m=new Map;return m.getOrInsertComputed(-0,k=>Object.is(k,0))&&m.has(-0)", true],
  ["const m=new Map([[1,'a']]);return m.getOrInsertComputed(1,null)", {"throws":"TypeError"}],
  ["const m=new Map([[1,'a']]);m.getOrInsertComputed(3,k=>{m.clear();m.set(2,'b');m.set(3,'c');m.set(4,'d');return 'e'});return [...m].join('|')", "2,b|3,e|4,d"],
  ["const m=new Map;m.getOrInsertComputed('x',k=>{m.set(k,1);m.set('y',2);m.delete(k);return 7});return [...m].join('|')", "y,2|x,7"],
  ["const m=new Map;try{m.getOrInsertComputed(1,k=>{m.set(3,4);throw 7})}catch{}return [...m].join()", "3,4"],
  ["const m=new Map;m.get=()=>7;m.set=()=>0;m.has=()=>true;return m.getOrInsert(2,6)+Map.prototype.get.call(m,2)", 12],
  ["const m=new Map;const it=m.keys();m.getOrInsert(1,9);const k=it.next().value;m.getOrInsertComputed(3,k=>k+1);return k+it.next().value", 4],
  ["const w=new WeakMap,k=Symbol('x');return w.getOrInsert(k,2)+w.getOrInsertComputed(k,()=>4)+w.get(k)", 6],
  ["const w=new WeakMap,k={};return w.getOrInsertComputed(k,x=>{w.set(x,4);return 8})+w.get(k)", 16],
  ["return new WeakMap().getOrInsert(Symbol.for('registered'),2)", {"throws":"TypeError"}],
  ["let called=false;try{new WeakMap().getOrInsertComputed(2,()=>called=true)}catch(e){return !called&&e instanceof TypeError}", true],
  ["return Map.prototype.getOrInsert.call(new WeakMap,{},3)", {"throws":"TypeError"}],
  ["return WeakMap.prototype.getOrInsertComputed.call(new Proxy(new WeakMap,{}),{},()=>3)", {"throws":"TypeError"}],
  ["return Map.prototype.getOrInsertComputed.length+WeakMap.prototype.getOrInsert.length", 4],
]);

checkHeap('heap ES2026 precise sums round once and consume the complete iterator', [
  ["return Object.is(Math.sumPrecise([]),-0)&&Object.is(Math.sumPrecise([-0,-0]),-0)", true],
  ["return Object.is(Math.sumPrecise([0,-0]),0)&&Object.is(Math.sumPrecise([-3,3,-0]),0)", true],
  ["return Math.sumPrecise([0.1,0.2,-0.3])", 2.7755575615628914e-17],
  ["return Math.sumPrecise([1e300,2,-1e300])", 2],
  ["return Math.sumPrecise([Number.MAX_VALUE,Number.MAX_VALUE,-Number.MAX_VALUE])", 1.7976931348623157e+308],
  ["return Math.sumPrecise([-Number.MAX_VALUE,-Number.MAX_VALUE])===-Infinity", true],
  ["return Math.sumPrecise([1,2**-53])", 1],
  ["return Math.sumPrecise([1,2**-53,Number.MIN_VALUE])", 1.0000000000000002],
  ["return Math.sumPrecise([1,-1,-Number.MIN_VALUE])", -5e-324],
  ["return Number.isNaN(Math.sumPrecise([Infinity,0,-Infinity]))", true],
  ["return Math.sumPrecise(new Set([1,2,-4]))", -1],
  ["return Math.sumPrecise([NaN,2n])", {"throws":"TypeError"}],
  ["return Math.sumPrecise([new Number(1)])", {"throws":"TypeError"}],
  ["return Math.sumPrecise({length:2,0:1,1:2})", {"throws":"TypeError"}],
  ["let log='';function* g(){try{yield NaN;log+='n';yield 3;log+='v'}finally{log+='f'}}return log+Number.isNaN(Math.sumPrecise(g()))+log", "truenvf"],
  ["let log='';function* g(){try{yield 1;yield {valueOf(){log+='bad'}}}finally{log+='f';throw 8}}try{Math.sumPrecise(g())}catch(e){return log+e.name}", "fTypeError"],
  ["let log='';const it={[Symbol.iterator](){return this},next(){throw 3},return(){log+='r'}};try{Math.sumPrecise(it)}catch(e){return log+e}", "3"],
  ["return Math.sumPrecise.name+Math.sumPrecise.length+Object.keys(Math).includes('sumPrecise')", "sumPrecise1false"],
]);

checkHeap('heap ES2026 Iterator.concat captures methods and closes only an open source', [
  ["return Iterator.concat().toArray().length", 0],
  ["return Iterator.concat([],new Set([1,2]),[],[3]).toArray().join()", "1,2,3"],
  ["return Iterator.concat('ab').toArray()", {"throws":"TypeError"}],
  ["return Iterator.concat(new String('ab')).toArray().join()", "a,b"],
  ["return Iterator.concat([1],{})", {"throws":"TypeError"}],
  ["return Iterator.concat({[Symbol.iterator]:1})", {"throws":"TypeError"}],
  ["let log='';let obj=k=>({get [Symbol.iterator](){log+='g'+k;return function(){log+='o'+k;return [k].values()}}});let it=Iterator.concat(obj(1),obj(2));log+='s';let a=it.next().value;log+=a;let b=it.next().value;log+=b;return log", "g1g2so11o22"],
  ["let log='';const it=Iterator.concat({[Symbol.iterator](){log+='open';return [1].values()}});log+=it.next().value;return log", "1"],
  ["let o={[Symbol.iterator](){return [2].values()}};let it=Iterator.concat([1],o);o[Symbol.iterator]=null;return it.toArray().join()", "1,2"],
  ["let calls=0,o={[Symbol.iterator](){calls++;return [3].values()}};let it=Iterator.concat(o);let x=it.return(4);return x.done&&x.value===undefined&&it.next().done&&!calls", true],
  ["let s='';function* g(n){s+=n;try{yield n}finally{s+='c'}}let it=Iterator.concat(g(1),g(2));it.next();it.return();it.return();return s", "1c"],
  ["let s='';const a={[Symbol.iterator](){return this},next(){throw 7},return(){s+='r';return {}}};const it=Iterator.concat(a);try{it.next()}catch(e){return s+e+it.next().done}", "7true"],
  ["let it;const x={[Symbol.iterator](){it.next()}};it=Iterator.concat(x);try{it.next()}catch(e){return e.name+it.next().done}", "TypeErrortrue"],
  ["let it;const x={[Symbol.iterator](){return this},next(){return {value:4}},return(){it.next()}};it=Iterator.concat(x);it.next();try{it.return()}catch(e){return e.name+it.next().done}", "TypeErrortrue"],
  ["let out=Iterator.concat([1,2],[3,4]).map(x=>x+1).take(3);return out.toArray().join()", "2,3,4"],
  ["let it=Iterator.concat([1]);return Object.getPrototypeOf(it)===Object.getPrototypeOf([].values().take(0))&&it[Symbol.iterator]()===it&&Object.prototype.toString.call(it)==='[object Iterator Helper]'", true],
  ["return Iterator.concat.name+Iterator.concat.length+Object.keys(Iterator).includes('concat')", "concat0false"],
  ["const i=Iterator.concat({[Symbol.iterator](){return 1}});return i.next()", {"throws":"TypeError"}],
  ["const i=Iterator.concat({[Symbol.iterator](){return this},next(){return {value:1}},return(){return 1}});i.next();return i.return()", {"throws":"TypeError"}],
]);

checkHeap('heap Error.isError and synchronous disposal track brands, suppression and ownership', [
  ["const e=new Error();const p=Proxy.revocable(e,{});p.revoke();return Error.isError(e)&&!Error.isError(p.proxy)&&!Error.isError(Error.prototype)", true],
  ["class E extends RangeError{}; const e=new E();Object.setPrototypeOf(e,null);return Error.isError(e)&&!Error.isError({[Symbol.toStringTag]:'Error'})", true],
  ["const e=SuppressedError(1,2,3);return e.error===1&&e.suppressed===2&&e.message==='3'&&e instanceof Error&&Error.isError(e)&&Object.keys(e).length===0", true],
  ["class E extends SuppressedError{};const e=new E(1,2);return e instanceof E&&e instanceof SuppressedError&&e.name==='SuppressedError'&&Error.isError(e)", true],
  ["const x=new DisposableStack(),s=[]; x.defer(()=>s.push(1)); x.adopt(2,n=>s.push(n)); const y=x.move(); y[Symbol.dispose](); return x.disposed&&y.disposed&&s.join()==='2,1'", true],
  ["const x=new DisposableStack();let s='';const o={get [Symbol.dispose](){s+='g';return function(){s+=this===o&&x.disposed?'d':'?'}}};if(x.use(o)!==o)return false;x.dispose();x.dispose();return s", "gd"],
  ["const x=new DisposableStack();x.defer(()=>{throw 1});x.defer(()=>{throw 2});x.defer(()=>{throw 3});try{x.dispose()}catch(e){return Error.isError(e)&&e instanceof SuppressedError&&e.error===1&&e.suppressed.error===2&&e.suppressed.suppressed===3}", true],
  ["const x=new DisposableStack();x.dispose();x.use(null)", {"throws":"ReferenceError"}],
  ["const x=new DisposableStack();return x.use(null)===null&&x.use()===undefined&&x[Symbol.dispose]===x.dispose&&x.dispose()===undefined", true],
  ["new DisposableStack().use(1)", {"throws":"TypeError"}],
  ["DisposableStack.prototype.move.call(Object.create(DisposableStack.prototype))", {"throws":"TypeError"}],
  ["DisposableStack()", {"throws":"TypeError"}],
  ["const x=new DisposableStack();let a=0;function* f(){try{yield 1}finally{a++}}const g=x.use(f());g.next();x.dispose();return a", 1],
  ["let n;Iterator.prototype[Symbol.dispose].call({return(){n=arguments.length;return 1}});return n", 0],
  ["const x=new DisposableStack();let s='';x.defer(()=>s+='a');x.defer(()=>{s+='b';x.dispose()});x.defer(()=>s+='c');x.dispose();return s", "cba"],
  ["const x=new DisposableStack();const a={get [Symbol.dispose](){throw 0}};x.dispose();x.use(a)", {"throws":"ReferenceError"}],
]);

checkHeap('heap asynchronous disposal awaits each resource and records competing errors', [
  ["const x=new AsyncDisposableStack();x.defer(()=>{throw 1});x.defer(()=>Promise.reject(2));try{await x.disposeAsync()}catch(e){return Error.isError(e)&&e instanceof SuppressedError&&e.error===1&&e.suppressed===2}", true],
  ["const x=new AsyncDisposableStack(),s=[];x.defer(async()=>{s.push(1);await 3;s.push(2)});x.adopt(3,async n=>s.push(n));const y=x.move();await y[Symbol.asyncDispose]();return x.disposed&&y.disposed&&s.join()==='3,1,2'", true],
  ["const x=new AsyncDisposableStack();let s='';x.use({[Symbol.dispose](){s+='d'},async [Symbol.asyncDispose](){s+='a';await 0;s+='b'}});const p=x.disposeAsync();s+='m';await p;return s", "amb"],
  ["const x=new AsyncDisposableStack();let s='';x.use({[Symbol.dispose](){s+='d';return {get then(){s+='t'}}}});await x.disposeAsync();return s", "d"],
  ["const x=new AsyncDisposableStack();let s='';x.defer(()=>s+='1');x.use(null);const p=x.disposeAsync();s+='2';await p;return s", "12"],
  ["const x=new AsyncDisposableStack();let s='';x.defer(()=>{s+='1';throw 9});x.defer(async()=>{s+='2';await 3;s+='3'});const p=x.disposeAsync();s+='4';try{await p}catch(e){s+=e}return s", "24319"],
  ["const x=new AsyncDisposableStack();let n=0;x.defer(async()=>n++);const p=x.disposeAsync();await x.disposeAsync();await p;return n", 1],
  ["const x=new AsyncDisposableStack();let n=0;x.use({[Symbol.dispose](){throw 8}});try{await x.disposeAsync()}catch(e){n+=e}return n", 8],
  ["const x=new AsyncDisposableStack();await x.disposeAsync();x.defer(()=>0)", {"throws":"ReferenceError"}],
  ["const x=new AsyncDisposableStack();return x[Symbol.asyncDispose]===x.disposeAsync&&Object.prototype.toString.call(x)==='[object AsyncDisposableStack]'", true],
  ["const x=new AsyncDisposableStack();let a=0;async function* f(){try{yield 1}finally{a++}}const g=x.use(f());await g.next();await x.disposeAsync();return a", 1],
  ["const m=Object.getPrototypeOf(Object.getPrototypeOf(async function*(){}.prototype))[Symbol.asyncDispose];let n;await m.call({return(){n=arguments.length;return Promise.resolve(5)}});return n", 0],
  ["const p=AsyncDisposableStack.prototype.disposeAsync.call({});return p instanceof Promise&&await p.catch(e=>e instanceof TypeError)", true],
  ["const x=new AsyncDisposableStack();x.use({[Symbol.asyncDispose]:1,[Symbol.dispose](){}})", {"throws":"TypeError"}],
  ["const x=new AsyncDisposableStack();x.adopt('a',n=>({then(resolve,reject){reject(n)}}));return await x.disposeAsync().catch(e=>e)", "a"],
], true);

compareScripts('heap script dynamic functions use the realm global lexical environment', [
  "let x=7;function a(){const x=1;return Function(\"return x\")()}a()",
  "\"use strict\";const f=Function(\"return this\");f()===globalThis",
  "let x=9;const f=Function(\"return ++x\");[f(),f(),x].join()",
  "let f=Function(\"return x\");f();let x=1",
  "var x=4;Function(\"x+=1\")();x",
  "function f(){return Function(\"return typeof f\")()}f()",
  "let f=Function(\"return (a)=>a+1\")(); f(2)",
  "function F(){var z=1;with({z:2}){return Function(\"return typeof z\")()}}F()",
  "Function(\"leaked = 7\")();delete leaked",
  "Function(\"return this===globalThis\").call(null)",
  "class A {#a=2; f(){return Function(\"return this.#a\")()}}new A().f()",
  "(function*(){}).constructor(\"yield x\")().next().value;var x=9",
]);

compare('heap Function constructor creates fresh global closures and preserves source', [
  "return Function(\"a1,a2,a3\", \"this.shifted=a1+a2+a3;\").apply({},\"abc\".split(\"\"))",
  "const o={};Function(\"a1,a2,a3\", \"this.shifted=a1+a2+a3;\").apply(o,[1,2,3]);return o.shifted",
  "return new Function(\"a\",\"b=1\",\"return a+b\")(2)",
  "return Function(\"return this===globalThis\")()",
  "const x=\"module\";return Function(\"return typeof x\")()",
  "const f=Function(\"return typeof anonymous\");return f()+\":\"+f.name+\":\"+f.length",
  "return Function(\"return typeof run0\")()",
  "return Function(\"a\",\"a\",\"a++;return arguments[0]*10+arguments[1]\")(3,7)",
  "return Function(\"return new.target\")()",
  "const C=Function(\"n\",\"this.x=n\");return (new C(4)).x",
  "return Function(\"a\", \"/* 😀 */return a + 1//ok\").toString()",
  "return Function(\"return class C {static /*a*/ m(){ return 1 }}\")().m.toString()",
  "return Function(\"x\",\"return function z(a){return x+a}\")(\"π\").toString()",
  "const f=Function(\"a/* c */\",\"b\",\"'use strict';return a/b\");return f(5n,3n)",
  "return Function(\"a=1\",\"'use strict'\")()",
]);

compare('heap Function constructor separates syntax and coercion effects', [
  "return Function(\"a\",\"a\",\"'use strict';return a\")()",
  "return Function(\"/*\",\"*/) {\")()",
  "return Function(\"a) { throw 8; } function bad(\", \"return 1\")()",
  "return Function(\"} function oops(){\")()",
  "return Function(\"return )\")()",
  "return Function(\"return 4; //\")()",
  "return Function(\"return \\\"\\ud800\\\"\")().charCodeAt(0)",
  "let log=\"\";try{Function({toString(){log+=\"p\";return \"x\"}},{toString(){log+=\"b\";return \"return x\"}})(4)}catch(e){log+=e.name}return log",
  "let log=\"\";try{Function({toString(){log+=\"p\";throw 7}},{toString(){log+=\"b\";return \"return x\"}})}catch(e){log+=e}return log",
  "return Function(Symbol())",
  "const F=Function;return F(\"return \"+ \"6\")()",
  "return globalThis[\"Function\"](\"return 7\")()",
  "return (()=>{}).constructor(\"return 8\")()",
  "return Reflect.construct(Function,[\"a\",\"return a*2\"])(7)",
  "class X extends Function{};const f=new X(\"return 2\");return f()===2&&f instanceof X",
  "function ALT(){}const f=Reflect.construct(Function,[\"return 4\"],ALT);return Object.getPrototypeOf(f)===ALT.prototype&&f()===4",
]);

compare('heap Function constructor handles aliases, generators, nesting and late errors', [
  "return Function.call(null, \"return 'hi'\")()",
  "const args=[\"a\",\"return a*2\"];return Function.apply(null, args)(3)",
  "return Function(...[\"x\", \"y\", \"return x-y\"])(4,6)",
  "return Function(`a, b`,`return a ** ${\"b\"}`)(3,4)",
  "return Function(\"return Function('x','return x*3')(4)\")()",
  "return Function(\"const o={n:23};with(o){return n}\")()",
  "return Function(\"x\",\"return ()=>x+1\")(1)()",
  "return Function()()",
  "const first=Function(\"return 0\"),second=Function(\"return 0\");return first!==second&&first.prototype!==second.prototype",
  "const F=(function*(){}).constructor;return [...F(\"a\", \"yield a;yield a+1\")(5)].join()",
  "return (function*(){}).constructor(\"return 5\")().next().value",
  "return (function*(){}).constructor(\"yield\",\"yield yield\")()",
  "const Function=x=>x;return Function(\"return )\")",
  "let count=0;const target=new Proxy(function(){},{get(t,k){if(k===\"prototype\")count++;return t[k]}});try{Reflect.construct(Function,[\"return )\"],target)}catch{}return count",
  "return Function(\"return arguments.callee.name\")()",
]);

compareAsync('heap Function constructor supports async and generator sources', [
  "const A=(async()=>{}).constructor;return await A(\"x\",\"return await x + 1\")(Promise.resolve(8))",
  "return await (async function(){}).constructor(\"return this===globalThis\")()",
  "const F=(async function*(){}).constructor;const it=F(\"a\",\"yield a;return 4\")(Promise.resolve(3));return (await it.next()).value+\":\"+(await it.next()).value",
  "return (async()=>{}).constructor(\"await\", \"return await 0\")",
  "return (async function*(){}).constructor(\"yield 1\").toString()",
  "const A=(async()=>{}).constructor;const f=A(\"return 7\");return !(\"prototype\" in f)&&await f()===7",
  "const f=Function(\"return async function(){return 7}\")();return await f()",
  "const A=(async()=>{}).constructor;return A(\"return await Promise.resolve(13)\")()",
]);

compareModules('heap Function constructor imports are relative to the originating module', [
  {
    "main.mjs": "import {load} from './sub/f.mjs';export async function read(){return (await load()).n}",
    "sub/f.mjs": "export const load=Function(\"return import('./value.mjs')\");",
    "sub/value.mjs": "export const n=7n;",
    "value.mjs": "export const n=2n;",
  },
  {
    "main.mjs": "import {make} from './sub/f.mjs';export async function read(){return (await make()()).n}",
    "sub/f.mjs": "export const make=Function(\"return ()=>import('./value.mjs')\");",
    "sub/value.mjs": "export let n='ok';",
  },
], true);

compareScripts('heap script Annex B declarations respect labels, formal parameters and catch barriers', [
  "{function f(){return 1}function f(){return 2}}typeof f==='function'?f():typeof f",
  "{let f;{function f(){}}}typeof f",
  "(function(){try{throw 1}catch(f){{function f(){return 3}}}return typeof f})()",
  "(function(){try{throw {f:1}}catch({f}){{function f(){return 3}}}return typeof f})()",
  "(function(){if(true)function arguments(){return 9};return typeof arguments})()",
  "(function(){return (()=>{{function arguments(){return 9}}return typeof arguments})()})()",
  "function h(c){if(c)function f(){};return typeof f}h(0)",
  "{f=3;function f(){};} f",
  "let x='x';if(true)function x(){};x",
  "{l:function f(){}}typeof f",
  "l:function f(){return 3} f()",
  "l:m:function f(){return 4} f()",
  "{function f(){return 3}}function f(){return 8};f()",
  "{function f(){return 3}};var f=4;f",
  "{function f(){return 3}}{function f(){return 4}}f()",
  "for(let f=0;f<2;f++){function f(){}} typeof f",
  "function h(a=()=>typeof f){if(true){function f(){}}return a()+typeof f}h()",
  "var host={f:3};with(host){function f(){return 4}} [typeof f,host.f].join()",
  "let before=typeof f;{let f=2; if(true)function f(){return 5}} [before,typeof f].join()",
  "function outer(){if(false){function x(){}}return x}x=4;outer()",
]);

compareScripts('heap script Annex B block functions publish at the statement and skip unexecuted branches', [
  "{function* f(){}}typeof f",
  "if(true)function f(){};typeof f",
  "(function(){function f(){return 2}{function f(){return 1}}return f()})()",
  "(function(f){if(true){function f(){}}return f})(4)",
  "\"use strict\";{function f(){return 1}}typeof f",
  "let f=7;{function f(){return 8}}f",
  "let f=7;{function f(){return 8}f()}",
  "function test(){let f=1;{function f(){return 2}}return f}test()",
  "function test(){let a=()=>f();{function f(){return 2}}return a()}test()",
  "function test(){let a=()=>f;{if(false)function f(){return 2}}return a()}test()",
  "function test(){if(true)function f(){return 2};return f()}test()",
  "function test(){if(false)function f(){}else function f(){return 3};return f()}test()",
  "function test(x){if(x){function f(){return 'a'}}else{function f(){return 'b'}}return f()}test(0)+test(1)",
  "function test(){var f=9;{const g=()=>f;function f(){return 6};f=10;}return f()}test()",
  "function test(){var f=9;start:{break start;function f(){return 6}}return f}test()",
  "function test(){var f=1;{f=2;function f(){};f=3}return f}test()",
  "function test(){let a='';for(let i=0;i<3;i++){a+=f();function f(){return i}}return a+f()}test()",
  "function test(x=4){if(true){function x(){}}return x}test()",
  "function test(){for(let x of [1]){{function x(){}}}return typeof x}test()",
  "function test(){switch(1){case 0:function f(){return 8};break;case 1: break}return f}test()",
]);

compareScripts('heap script Annex B switch and loop bodies keep distinct bindings and closure addresses', [
  "function test(){switch(1){case 0:break;case 1:function f(){return 9}}return f()}test()",
  "function test(){switch(1){default:let f=2;case 1:{function f(){}}}return typeof f}test()",
  "function test(){switch(1){case 0:break;default:function f(){return 9}}return f()}test()",
  "switch(0){case 0: function f(){return 4};break} f()",
  "if(true) function f(){return 4};f()",
  "if(false) function f(){return 3};[this.hasOwnProperty('f'), typeof f,delete this.f].join()",
  "if(true) function f(){return 1} else function f(){return 2}f()",
  "function test(){with({f:8}){function f(){return 3}}return f()}test()",
  "function test(){return (()=>{if(true){function x(){return 2}}return x()})()}test()",
  "var x=9;function test(){let before=x;{function x(){}}return before}test()",
  "var x=9;function test(){try{throw 5}catch(x){if(false)function x(){}}return x}test()",
  "var x=9;function test(){try{throw {x:5}}catch({x}){if(false)function x(){}}return x}test()",
  "var a=0;{a=f();l:function f(){return 5}}a+f()",
  "function h(){lab:function foo(){return 8}return foo()}h()",
  "{async function f(){}}typeof f",
  "function h(){return ((a)=>{if(true){function a(){}}return a})(6)}h()",
  "function h(){class A {static {if(true){function x(){}}this.n=typeof x}}return A.n}h()",
  "function h(){var args=arguments;{function arguments(){return 5}}return typeof args+arguments()}h()",
  "function h(arguments){if(true)function arguments(){};return arguments}h(4)",
  "function h(){if(true){function value(){return 6}}return function(){return value()}}h()()",
]);

// B.3.2.2 copies the function into the variable environment and returns
// an empty completion. §14.6.2 fills it with undefined for an if branch.
// Node 22 exposes the copied function as the completion in these cases.
test('heap script Annex B declaration copies preserve empty completions', t => {
  checkScripts(t, [
    ["({a:3});if(true)function f(){}", undefined],
    ["1;if(false)function f(){}else function g(){}", undefined],
    ["4;{function f(){}}", 4],
    ["3;{1; function f(){}}", 1],
    // A var in this inner block would conflict with the outer lexical f.
    ["{function f(){return 1}{function f(){return 2}}} f()", 1],
  ]);
});

checkHeap('heap ES2026 hex and Base64 methods validate alphabets, padding, whitespace and brands', [
  ["return Uint8Array.fromHex('00BEEFff').toHex()", "00beefff"],
  ["return Uint8Array.fromHex('').length", 0],
  ["return Uint8Array.fromHex('0')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromHex('ff 0')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromHex('1\\udc00')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromHex(new String('FF'))", {"throws":"TypeError"}],
  ["class T extends Uint8Array{}const x=T.fromHex('ff');return x.constructor===Uint8Array&&!(x instanceof T)&&x.length===1&&x[0]===255", true],
  ["const a=new Uint8Array(5).fill(1),b=a.subarray(1,4);let r=b.setFromHex('ff0022aa');return a.toHex()+':'+JSON.stringify(r)", "01ff002201:{\"read\":6,\"written\":3}"],
  ["const a=new Uint8Array(2);try{a.setFromHex('FF??')}catch(e){return e.name+a.toHex()}", "SyntaxErrorff00"],
  ["const a=new Uint8Array(1);try{a.setFromHex('fF1')}catch(e){return e.name+a.toHex()}", "SyntaxError00"],
  ["const a=new Uint8Array(0);return a.setFromHex('!!').read", 0],
  ["return Uint8Array.prototype.toHex.call(new Uint8ClampedArray(1))", {"throws":"TypeError"}],
  ["return new Uint8Array([77,97,110]).toBase64()", "TWFu"],
  ["return new Uint8Array([251,255]).toBase64()", "+/8="],
  ["return new Uint8Array([251,255]).toBase64({alphabet:'base64url',omitPadding:1})", "-_8"],
  ["return Uint8Array.fromBase64('-_8=',{alphabet:'base64url'}).toHex()", "fbff"],
  ["return Uint8Array.fromBase64(' \\tZ g\\r=\\n=\\f').toHex()", "66"],
  ["return Uint8Array.fromBase64('Zg\\v==')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('Zg\\u00a0==')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('A',{lastChunkHandling:'stop-before-partial'}).length", 0],
  ["return Uint8Array.fromBase64('Zg',{lastChunkHandling:'strict'})", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('Zh==',{lastChunkHandling:'strict'})", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('Zh==').toHex()", "66"],
  ["return Uint8Array.fromBase64('Zm9=',{lastChunkHandling:'strict'})", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('Zm8=',{lastChunkHandling:'strict'}).toHex()", "666f"],
  ["return Uint8Array.fromBase64('AA=A')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('AA==BB==')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('-_8=')", {"throws":"SyntaxError"}],
  ["return Uint8Array.fromBase64('Aa==',{alphabet:'Base64'})", {"throws":"TypeError"}],
  ["return Uint8Array.fromBase64('aa==',{lastChunkHandling:'ignore'})", {"throws":"TypeError"}],
  ["return Uint8Array.fromBase64('AA==',null)", {"throws":"TypeError"}],
  ["return new Uint8Array([1]).toBase64(true)", {"throws":"TypeError"}],
]);

checkHeap('heap ES2026 byte decoders commit complete chunks and revalidate after option getters', [
  ["const a=new Uint8Array(3);const r=a.setFromBase64('TWFu !');return [r.read,r.written,a.toHex()].join()", "4,3,4d616e"],
  ["const a=new Uint8Array(3);return a.setFromBase64('TWFu ').read", 4],
  ["const a=new Uint8Array(1);return a.setFromBase64('TWFu').read", 0],
  ["const a=new Uint8Array(2);return a.setFromBase64('TWFu').written", 0],
  ["const a=new Uint8Array(1);return a.setFromBase64('TW!u')", {"throws":"SyntaxError"}],
  ["const a=new Uint8Array(1);const r=a.setFromBase64('Zg==  ');return [r.read,r.written,a[0]].join()", "6,1,102"],
  ["const a=new Uint8Array(5);const r=a.setFromBase64('T W Fu  Zg=',{lastChunkHandling:'stop-before-partial'});return [r.read,r.written,a.toHex()].join()", "6,3,4d616e0000"],
  ["const a=new Uint8Array(4);try{a.setFromBase64('TWFu@')}catch(e){return e.name+a.toHex()}", "SyntaxError4d616e00"],
  ["const a=new Uint8Array(5).fill(1);const r=a.subarray(1,4).setFromBase64('TWFu');return a.toHex()+':'+Object.keys(r).join()", "014d616e01:read,written"],
  ["const a=new Uint8Array(2);const opt={get alphabet(){a[0]=255;return 'base64url'},get omitPadding(){a[1]=255;return true}};return a.toBase64(opt)", "__8"],
  ["const b=new ArrayBuffer(2,{maxByteLength:8}),a=new Uint8Array(b);return a.setFromBase64('TWFu',{get alphabet(){b.resize(3)}}).written", 3],
  ["const b=new ArrayBuffer(4,{maxByteLength:8}),a=new Uint8Array(b,0,4);b.resize(0);a.setFromBase64('TWFu',{get alphabet(){b.resize(4)}});return a.toHex()", "4d616e00"],
  ["const a=new Uint8Array(3);let s='';try{a.setFromBase64('AA==',{get alphabet(){a.buffer.transfer();s+='a'},get lastChunkHandling(){s+='b'}})}catch(e){return s+e.name}", "abTypeError"],
  ["let n=0;try{Uint8Array.prototype.toBase64.call(new Int8Array(3),{get alphabet(){n++}})}catch(e){return e.name+n}", "TypeError0"],
  ["let n=0;try{new Uint8Array().setFromBase64({toString(){n++}},{get alphabet(){n++}})}catch(e){return e.name+n}", "TypeError0"],
  ["const a=new Uint8Array(1);const p=new Proxy(a,{});return p.toBase64()", {"throws":"TypeError"}],
  ["const a=Uint8Array.fromBase64.call(null,'Zm8=');return a.byteLength===a.length&&a.buffer.byteLength===2&&a.toHex()==='666f'", true],
  ["const a=new Uint8Array(1);return a.setFromBase64('Zg==',{get alphabet(){throw new RangeError()}})", {"throws":"RangeError"}],
  ["const x=Object.getOwnPropertyDescriptor(Uint8Array.prototype,'setFromHex');return x.value.length===1&&x.value.name==='setFromHex'&&x.writable&&x.configurable&&!x.enumerable", true],
  ["const a=Uint8Array.fromHex('00feff');return Uint8Array.fromBase64(a.toBase64({alphabet:'base64url'}),{alphabet:'base64url',lastChunkHandling:'strict'}).toHex()", "00feff"],
]);

compareScripts('heap script eval shares live bindings and preserves strict lexical scope', [
  "eval('var x=3');x",
  "let x=2;eval('x+=3');x",
  "let x=2;eval('var x=4');x",
  "const x=5;eval('let x=3;x')",
  "let x=2;(0,eval)('x+=5');x",
  "let x=2;function f(){let x=3;return (0,eval)('x')}f()",
  "function f(){var x=1;eval('var x=3');return x}f()",
  "function f(){eval('var x=1');return [delete x,typeof x].join()}f()",
  "function f(){let f=()=>typeof x;let a=f();eval('var x=8');return [a,f(),x].join()}f()",
  "function f(){let a=()=>x;eval('var x=8');return a}f()()",
  "function f(){eval('var x=8');return eval('++x')}f()",
  "function f(){eval(\"var x=8;eval('var y=2');x+y\");return x+y}f()",
  "function f(){const a=eval(\"let x=8;()=>++x\");return a()+a()}f()",
  "function f(){eval(\"let x=8;function a(){return ++x}\");return a()+a()}f()",
  "function f(){let x=8;return eval(\"function a(){return ++x}a();a()\")}f()",
]);

compareScripts('heap script eval honors parameter, catch and with environments', [
  "function f(){let x=8;try{eval(\"var y=3; var x=5\")}catch(e){return e.name+typeof y}}f()",
  "function f(){let x=8;eval(\"'use strict';var x=5\");return x}f()",
  "function f(){let x=8;eval(\"x=9\");return x}f()",
  "function f(){let x=8;eval(\"let x=9\");return x}f()",
  "function f(){let x=3;{let y=2;eval('var x=4')}return x}f()",
  "function f(){let o={x:3};with(o){eval('var x=4')}return [x,o.x].join()}f()",
  "function f(){let o={x:3};with(o){eval('function x(){return 4}')}return [x(),o.x].join()}f()",
  "function f(){try{throw 5}catch(x){eval('var x=4');if(x!==4)return false}return x===undefined}f()",
  "function f(){try{throw {x:5}}catch({x}){eval('var x=4');return x}}f()",
  "function f(){try{throw 2}catch(x){{let x;eval('var x')}}}f()",
  "function f(x){eval('var x=9');return x+arguments[0]}f(2)",
  "function f(x){eval('function x(){return 7}');return x()===arguments[0]()}f(2)",
  "function f(a=1){eval('var a');return typeof a}f()",
  "function f(a=eval(\"var x=4;0\")){return a+x}f()",
  "function f(a=eval('var a=2')){return a}f()",
]);

compareScripts('heap script eval resolves Annex B declarations and global variables', [
  "function f(a=eval('var b=3'),b=2){return b}f()",
  "function f(a=eval('var arguments=7')){return arguments}f()",
  "function f(a=eval(\"var x=4;()=>x\")){eval(\"var x=8\");return a()+x}f()",
  "function f(){return (()=>eval(\"var x=4;x\"))()}f()",
  "function f(){return (x=>eval(\"var x=5;x\"))(3)}f()",
  "function f(){const g=()=>{eval('var x=7');return x};return g()+\":\"+typeof x}f()",
  "function f(){eval(\"function a(){'use strict';return this}\");return a()===undefined}f()",
  "function f(){eval('var x=2');let g=()=>x;delete x;eval('var x=9');return g()}f()",
  "function f(){eval(\"var x=2\");let g=()=>typeof x;delete x;return g()}f()",
  "function f(){eval(\"var x=1\");let old=x;eval(\"var x\");return x===old}f()",
  "function f(){let x=4;return eval(\"var a=1;{let x=7;function g(){return x}};g()\")}f()",
  "function f(){let x=4;eval(\"{function x(){return 7}}\");return x}f()",
  "function f(){try{throw 2}catch(x){eval('{function x(){return 8}}')}return typeof x}f()",
  "function f(x){eval('{function x(){return 5}}');return x()}f(2)",
  "function f(){eval('if(false) function f(){}');return typeof f}f()",
]);

compareScripts('heap script eval distinguishes direct calls from aliases and shadowing', [
  "function f(){eval(\"function h(){return 2}\");return delete h+\":\"+typeof h}f()",
  "eval(\"var a=1;function b(){}\");[delete a,delete b].join()",
  "var a=3;eval(\"var a=1\");[a,delete a].join()",
  "eval('this')===globalThis",
  "eval(\"new.target\")",
  "eval(\"0;super.x\")",
  "function f(){let x=7;const g=eval;return g(\"typeof x\")}f()",
  "function f(){const eval=x=>x;return eval(\"bad )\")}f()",
  "function f(){let x=3;with({eval}){return eval(\"x\")}}f()",
  "function f(){eval(\"function g(){return this===globalThis}\");return g()}f()",
  "let y=1;try{eval(\"var a=++y;throw 7\")}catch{};a+y",
  "function f(){let x=2;return eval(\"x++\")+x}f()",
  "eval('var x=1;');eval('let x=4;x')+x",
  "eval(\"var f=7;\");(0,eval)(\"f+1\")",
  "{let a=2;eval(\"a*=4\");a}",
]);

compare('heap eval returns statement completions and captures local cells', [
  "return eval(\"1+2*3\")",
  "return eval(\"1;let x=0;\")",
  "return eval(\"1;{};\")",
  "return eval(\"4;try{7}finally{8}\")",
  "return eval(\"4;switch(2){case 1:3;break;case 2:9;break;}\")",
  "return eval(\"for(let i=0;i<3;i++){i**2}\")",
  "return eval('')",
  "return eval(\"/*abc*/\")",
  "return eval(\"let n=3;n++\")",
  "return eval(\"let x=4;()=>++x\")()",
  "return eval(\"function add(x){return x+2}add(5)\")",
  "let x=8;eval(\"x+=2\");return x",
  "let x=8;return eval(\"var x=9;x++\")+x",
]);

compare('heap eval keeps direct references and argument order', [
  "let x=2;return eval(\"let x=3;x\")+x",
  "function f(x){return eval(\"arguments[0]+x\")}return f(4)",
  "return eval(\"new Function('return 4')()\")",
  "let x=3;return eval(\"eval('x+7')\")",
  "const a=eval(\"x=>x+1\");return a.toString()",
  "const x=8;return eval(`x + ${3}`)",
  "const src=\"x + 1\";const x=2;return eval(src)",
  "let x=9;return (eval)(\"x\")",
  "let x=2;return eval(\"x++\", x=6)+x",
  "return eval(32)",
  "const o={toString(){throw 1}};return eval(o)===o",
]);

compare('heap eval checks strict syntax before side effects', [
  "return eval(\"with({}){}\")",
  "return eval(\"return 2\")",
  "return eval(\"let x; let x;\")",
  "return eval(\"let x=x\")",
  "return eval(\"delete x\")",
  "let a=1;try{eval(\"a=2;let 9\")}catch(e){return a+e.name}",
  "let a=1;try{eval(\"a=2;throw 3\")}catch(e){return a+e}",
  "return eval(\"var n=010;n\")",
  "return eval(\"import.meta\")",
  "return eval(\"await 1\")",
  "return eval(\"1+\\\\\")",
  "return eval(\"2+3; //ok\")",
  "return eval(\"class C{static f(){return 9}};C.f()\")",
  "return eval(\"var y=1;y\")+\":\"+typeof y",
  "let x=4;return eval(\"(()=>x*2)()\")",
]);

compare('heap eval runs indirect calls with the global this binding', [
  "let local=7;return (0,eval)(\"typeof local\")",
  "const x=2,e=eval;return e(\"typeof x\")",
  "let x=3;return eval?.(\"typeof x\")",
  "let x=4;return eval.call(null,\"typeof x\")",
  "let x=5;return globalThis.eval(\"typeof x\")",
  "return (0,eval)(\"this===globalThis\")",
  "return (0,eval)(\"with({a:42})a\")",
  "return (0,eval)(\"'use strict';with({}){}\")",
  "return (0,eval)(\"var a=7; a;\")+globalThis.a",
  "return (0,eval)(\"var b=8; delete b\")",
  "return (0,eval)(\"let x=2;x\")+\":\"+(0,eval)(\"typeof x\")",
  "const o={eval(x){return this.k+x},k:3};return o.eval(5)",
]);

compare('heap eval inherits this, super, private names and the new target', [
  "function C(){return eval(\"new.target\")===C?{n:1}:{n:2}}return new C().n",
  "function f(){return eval(\"new.target\")}return f()",
  "function f(){return eval(\"this.k\")}return f.call({k:7})",
  "class A { #n=8; get(){return eval(\"this.#n\")} }return new A().get()",
  "class A { #n=8; get(){return eval(\"x=>#n in x\")} }const o=new A();return o.get()(o)",
  "class A { get(){return eval(\"false && this.#x\")} }return new A().get()",
  "class A {m(){return 5}} class B extends A {m(){return eval(\"super.m() + 2\")}}return new B().m()",
  "class A {constructor(x){this.x=x}} class B extends A {constructor(){eval(\"super(4)\")}}return new B().x",
  "class A{f(){return eval(\"super()\")}}return new A().f()",
  "function f(){return eval(\"super.x\")}return f()",
  "class A{#x=5;n=eval(\"this.#x\")}return new A().n",
  "class A{k=eval(\"arguments\")}return new A().k",
  "class A{static m(){return eval(\"(()=>super.toString.call([1,2]))()\")}}return A.m()",
  "class A{m(){return eval(\"class B{#x=9; f(){return this.#x}}; new B().f()\")}}return new A().m()",
  "return (0,eval)(\"new.target\")",
  "let a=0;try{eval(\"a=1;this.#bad\")}catch(e){return a+e.name}",
  "function f(){return eval(\"(()=>arguments[0])()\")}return f(\"yes\")",
  "const f=eval(\"class C { static /* x*/ m(){return 1} };C.m\");return f.toString()",
]);

// ECMA-262 §§13.3.6.1 and 13.3.8.1 apply direct evaluation after
// ArgumentListEvaluation, including spread. Node 22 uses indirect eval here.
checkHeap('heap eval recognizes direct references with spread arguments', [
  ["let x=5;return eval(...['x'])", 5],
  ["let x=2;return eval(...['++x'],x=7)+x", 16],
  ["let x=2;return (0,eval)(...['typeof x'])", "undefined"],
  ["let x=8;return eval?.(...['typeof x'])", "undefined"],
]);
