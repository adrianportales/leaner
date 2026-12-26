// Only the test driver uses Node. Copy the native executable and clear its environment.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';

const root = fileURLToPath(new URL('../../', import.meta.url));
const hello = readFileSync(join(root, 'examples/runtime/hello.js'));

test('the script fixture has the reviewed UTF-8 bytes including one LF', () => {
  assert.deepEqual(hello, Buffer.from('console.log(1 + 2 * 3);\n'));
});

test('the standalone executable reads scripts with an empty environment', t => {
  const dir = mkdtempSync(join(tmpdir(), 'lemma-runtime-'));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const name = process.platform === 'win32' ? 'lemma.exe' : 'lemma';
  const bin = join(dir, name);
  copyFileSync(join(root, '.lake/build/bin', name), bin);

  function run(args, status, out, err) {
    const p = spawnSync(bin, args, { cwd: dir, env: {}, windowsHide: true, timeout: 10_000 });
    assert.ifError(p.error);
    assert.equal(p.signal, null);
    assert.equal(p.status, status, p.stderr.toString());
    assert.deepEqual(p.stdout, Buffer.from(out));
    if (err instanceof RegExp) assert.match(p.stderr.toString(), err);
    else assert.deepEqual(p.stderr, Buffer.from(err));
  }

  function script(input, output, status = 0, error = '') {
    writeFileSync(join(dir, 'hello.js'), input);
    run(['run', 'hello.js'], status, output, error);
  }

  script(hello, '7\n');
  script('"use strict";function f(){return 7;}console.log(f());', '7\n');
  script('"use strict";missing=1;', '', 1, /referenceError/);
  script('function f(){"use strict";undefined=1;}f();', '', 1, /typeError/);
  script('"use strict";console.log(1);if(false){let eval;}', '', 1, /syntax error/);
  script('"use strict";let obj={static:1};console.log(obj.static);', '1\n');
  script('function f([x]){"use strict";return x;}', '', 1, /syntax error/);
  script('try{throw 7;}catch(e){console.log(e);}finally{console.log(8);}', '7\n8\n');
  script('function E(m){this.message=m;}try{throw new E("bad");}catch(e){console.log(e.message);}', 'bad\n');
  script('class A{constructor(n){this.x=n;}getX(){return this.x;}}' +
    'class B extends A{constructor(n){super(n+1);}getX(){return super.getX()+2;}}' +
    'console.log(new B(4).getX());', '7\n');
  script('class E extends Error{constructor(m){super(m);this.name="E";}}' +
    'try{throw new E("bad");}catch(e){console.log(e.name+e.message);}', 'Ebad\n');
  script('class A{constructor(){}constructor(){}}', '', 1, /syntax error/);
  script('class A{constructor(){super();}}', '', 1, /syntax error/);
  script('class A{}class B extends A{f(){super();}}', '', 1, /syntax error/);
  script('super();', '', 1, /syntax error/);
  script('class E extends Error {}try{throw new E("x");}catch(e){console.log(e.message);console.log(e instanceof E);}', 'x\ntrue\n');
  script('function E(){}throw new E();', '', 1, /uncaught E/);
  script('try{throw TypeError("bad");}catch({name,message}){console.log(name+message);}', 'TypeErrorbad\n');
  script('try{throw 0;}catch(e){let e;}', '', 1, /syntax error/);
  script('try{}', '', 1, /syntax error/);
  script('try{throw\n1;}catch{}', '', 1, /syntax error/);
  script('throw new TypeError("broken");', '', 1, /typeError/);
  script(readFileSync(join(root, 'examples/runtime/private-counter.js')), '7\n1\ntrue\nfalse\n');
  script('console.log(1);class C{#x;static #x;}', '', 1, /syntax error/);
  script(readFileSync(join(root, 'examples/runtime/descriptors.js')), '5\nfalse\nfalse\ntrue\n');
  script(readFileSync(join(root, 'examples/runtime/arrays.js')), '5\nfalse\n7\ntrue\n');
  script(readFileSync(join(root, 'examples/runtime/species.js')), '8\nfalse\ntrue\n');
  script('let a=[,2];Array.prototype[0]=7;console.log(a.slice()[0]);', '7\n');
  script('let a=[];a.constructor={[Symbol.species]:3};a.slice();', '', 1, /typeError/);
  script('let f=function self(n){if(n)return self(false);return 3;};console.log(f(true));', '3\n');
  script('let f=function(n){return function(){return n+=1;};};let g=f(1);' +
    'console.log(g());console.log(g());', '2\n3\n');
  script('let a=[1,2];Object.freeze(a);a[0]=4;console.log(a[0]);', '1\n');
  script('"use strict";let a=Object.freeze([1]);a[0]=4;', '', 1, /typeError/);
  script("let a=[];a.length='1.5';", '', 1, /rangeError/);
  script("let a=[1,2,3];Object.defineProperty(a,1,{configurable:false});a.length=0;" +
    "console.log(a.length);console.log(Object.hasOwn(a,2));", '2\nfalse\n');
  script('const o=Object.freeze({a:1});o.a=2;console.log(o.a);', '1\n');
  script('"use strict";const o=Object.freeze({a:1});o.a=2;', '', 1, /typeError/);
  script('let o=Object.seal({x:2});console.log(delete o.x);', 'false\n');
  script('"use strict";let o=Object.seal({x:2});delete o.x;', '', 1, /typeError/);
  script('class A{f(){return this;}}let f=new A().f;console.log(f());', 'undefined\n');
  script(readFileSync(join(root, 'examples/runtime/score.js')), '4\n7\n7\n');
  script('console.log(1);class C{#m(){}#m;}', '', 1, /syntax error/);
  script('class C{get #x(){}static set #x(v){}}', '', 1, /syntax error/);
  script('class C{get #x(){}get #x(){}}', '', 1, /syntax error/);
  script('class C{#x(){}f(){super.#x=1;}}', '', 1, /syntax error/);
  script('class C{#m(){}f(){this.#m=1;}}new C().f();', '', 1, /typeError/);
  script('class C{#constructor;}', '', 1, /syntax error/);
  script('class C{f(){return this.#missing;}}', '', 1, /syntax error/);
  script('class C{#x;}let c=new C();console.log(c.#x);', '', 1, /syntax error/);
  script('const C=class{#x;static get(v){return v.#x;}};C.get({});', '', 1, /typeError/);
  script('let x=1;let A=class B{static get(){return B.name;}};console.log(A.get());','B\n');
  script(readFileSync(join(root, 'examples/runtime/classes.js')), '5\n10\n1\n');
  script(readFileSync(join(root, 'examples/runtime/flip.js')), 'false\ntrue\n');
  script(readFileSync(join(root, 'examples/runtime/choose.js')), 'hello\nfallback\n');
  script('function f(x){if(x) return 1; else return 2;}console.log(f(""));console.log(f("0"));',
    '2\n1\n');
  script('function f(x){if(!x){return 1;}else if(x){return 2;}else{return missing;}}' +
    'console.log(f(false));console.log(f(true));', '1\n2\n');
  script('function id(y){return y;}function f(x){if(id(x))return x+1;return f(x);}' +
    'console.log(f(2));', '3\n');
  script('function f(x){if(x)return 1;else return missing;}console.log(f(false));',
    '', 1, /referenceError/);
  script('console.log(1);function f(x){if(x)return 1;else return 2+;}console.log(f(true));',
    '', 1, /syntax error/);
  script('function f(x){if()return 1;return 2;}', '', 1, /syntax error/);
  script('function f(x){if(x)else return 2;}', '', 1, /syntax error/);
  script('function f(x){if(x)return 1;else}', '', 1, /syntax error/);
  script('function f(x){if(x)if(!x)return 1;else return 2;return 3;}' +
    'console.log(f(true));console.log(f(false));', '2\n3\n');
  script('function f(x){if(x)return 1;}console.log(f(false));console.log(f(true));',
    'undefined\n1\n');
  script('function f(x){if(x)return\n1;else return 2;}', '', 2, /unsupported/);
  script('function f(x){if(x)if(x)return 1;return 2;else return 3;}', '', 1, /syntax error/);
  script(readFileSync(join(root, 'examples/runtime/announce.js')), 'empty\nhello\nundefined\n');
  script(readFileSync(join(root, 'examples/runtime/bindings.js')), '3\n14\n');
  script(readFileSync(join(root, 'examples/runtime/patterns.js')), '19\n');
  script('let a=2,b=3;[a,b]=[b,a];console.log(a);console.log(b);' +
    '({x:a,b}={x:1,b:5});console.log(a+=b);', '3\n2\n6\n');
  script('const src={x:[1,2],y:3};const {x:[a,,b=a],...r}=src;' +
    'console.log(b);console.log(r.x);console.log(r.y);', '1\nundefined\n3\n');
  script('let a=1;function f({b=a,c=b}){let a=5;return c;}console.log(f({}));', '1\n');
  script('let n=0;const [a=n+=1,b=missing,c=n+=2]=[null,false];' +
    'console.log(a);console.log(b);console.log(c);console.log(n);', 'null\nfalse\n2\n2\n');
  script('let [first,...rest]="😀ab";console.log(first);console.log(rest.length);console.log(rest[1]);',
    '😀\n2\nb\n');
  script('let [a=b,b]=[];', '', 1, /referenceError/);
  script('const x=1;[x]=[2];', '', 1, /typeError/);
  script('let []={};', '', 1, /typeError/);
  script('let {}=null;', '', 1, /typeError/);
  for (const bad of ['let [x];', 'let {x,y:x}={};', 'let [...x,]=[];', 'let {...x,y}={};',
    'function f([x,x]){}', 'if(false){let [x]=[];let x;}']) {
    script('console.log(7);'+bad, '', 1, /syntax error/);
  }
  script('let x=2; x+=3;x*=4;x-=2;x/=3;x%=4;x**=3;console.log(x);' +
    'x|=3;x&=7;x^=6;x<<=2;x>>=1;x>>>=1;console.log(x);', '8\n5\n');
  script('let x=1,y=3;console.log(x+=y*=2);console.log(y);console.log(x);', '7\n6\n7\n');
  script('let x=2;function f(y){x=20;return y;}x+=f(3);console.log(x);', '5\n');
  script('let s="a";s+=2*3;console.log(s);let n=0;n-=1;n>>>=1;console.log(n);', 'a6\n2147483647\n');
  script('const a=false,b=true,c=0;a&&=missing(1);b||=missing(1);c??=missing(1);' +
    'let x;x??=2;x&&=3;let y="";y||="ok";console.log(x);console.log(y);', '3\nok\n');
  script('const x=1;x+=1;', '', 1, /typeError/);
  script('const x=1;x+=missing;', '', 1, /referenceError/);
  script('x+=1;let x;', '', 1, /referenceError/);
  script('let x, y=2;console.log(x);x=y+1;const a=x,b=a*2;console.log(b);', 'undefined\n6\n');
  script('let x=1;{x=2;{const x=3;console.log(x);}console.log(x);}console.log(x);', '3\n2\n2\n');
  script('function f(x){let y=x;{const x=5;return x+y;}}console.log(f(2));', '7\n');
  script('let x=1;function bump(y){x=x+y;return x;}let z=bump(2)+bump(3);console.log(z);console.log(x);',
    '9\n6\n');
  script('let a=1;function f(a){a=a+1;return a;}console.log(f(4));console.log(a);', '5\n1\n');
  script('let x=1;{console.log(x);let x=2;}', '', 1, /referenceError/);
  script('let x=x;', '', 1, /referenceError/);
  script('let a=b,b=1;', '', 1, /referenceError/);
  script('let x=1;{x=2;const x=3;}', '', 1, /referenceError/);
  script('function f(x){return x;}{f(1);let f;}', '', 1, /referenceError/);
  script('const x=1;x=2;', '', 1, /typeError/);
  script('const x=1;x=missing;', '', 1, /referenceError/);
  script('{let x=1;}console.log(x);', '', 1, /referenceError/);
  for (const bad of ['const x;', 'let x=;', 'let x, x;', 'let x;const x=1;',
    'let x;function x(y){}', 'function f(x){const x=2;}', 'if(true)let x=1;',
    'if(false){let x;let x;}', 'let x;let \\u0078;']) {
    script('console.log(7);'+bad, '', 1, /syntax error/);
  }
  script('if(true) if(false) console.log(1);else console.log(2);console.log(3);', '2\n3\n');
  script('{console.log(1);{};console.log(2);}', '1\n2\n');
  script('function empty(x){}console.log(!empty(1));console.log("result: "+empty(2));',
    'true\nresult: undefined\n');
  script('function g(x){console.log(x);return x+1;}function f(x){g(7);return g(x)+x;}' +
    'console.log(f(2));', '7\n2\n5\n');
  script('function f(x){if(x){return;missing(x);}return 5;}console.log(f(true));', 'undefined\n');
  script('function f(x){if(x){console.log(x);}console.log(2);}f(1);f(0);', '1\n2\n2\n');
  script('function f(x){if(x)return 1; console.log(2+);}console.log(f(true));', '', 1, /syntax error/);
  script('if(false){return 1;}', '', 1, /return outside function/);
  script('if(true){console.log(1);', '', 1, /syntax error/);
  script('function f(x){function nested(y){}return 1;}', '', 2, /unsupported/);
  script('function f(x){\\u0069f(x)return 1;return 2;}', '', 1, /syntax error/);
  script(String.raw`function \u{10400}(π) { return !\u03C0; } c\u006Fnsole.lo\u0067(𐐀(false));`, 'true\n');
  script(String.raw`function f\u200D(a\u0031){return a1;}console.log(f\u{200d}(42));`, '42\n');
  script('\ufeff\u1680console\u2009.\u00a0log(\u205f7\u3000)\u202f;', '7\n');
  script('\ufeff#!not-first', '', 1, /^hello\.js:1:4: syntax error/);
  script(String.raw`console.log(7); \u0023!`, '', 1, /^hello\.js:1:17: syntax error/);
  script(String.raw`console.log(\u0074rue);`, '', 1, /syntax error/);
  script(String.raw`#\x21`, '', 1, /syntax error/);
  script(String.raw`\043!`, '', 1, /syntax error/);
  script(String.raw`#!\u0023!` + '\nconsole.log(1);', '1\n');
  script('console.log("hello, 世界");console.log(\'👋\');', 'hello, 世界\n👋\n');
  script(String.raw`console.log("A\x62\u0063\u{1f680}");`, 'Abc🚀\n');
  script(String.raw`console.log("\"\'\\\0\b\f\n\r\t\v\q");`, '"\'\\\0\b\f\n\r\t\vq\n');
  script(String.raw`console.log("\uD83D" + "\uDE80");console.log("\uD800!\uDC00");`, '🚀\n�!�\n');
  script('console.log("x\u2028\u2029y");', 'x\u2028\u2029y\n');
  for (const br of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    script('console.log("left\\' + br + 'right");', 'leftright\n');
  }
  script('function greet(x){return "hello " + x;} console.log(greet("there"));', 'hello there\n');
  script('console.log(1+2+"!"+true);console.log("4" + 2*3);console.log("2.5"*2);', '3!true\n46\n5\n');
  script('console.log(!"");console.log(!"false");', 'true\nfalse\n');
  script('console.log("/* literal */ #! //");', '/* literal */ #! //\n');
  script('console.log(1); console.log("incomplete);', '', 1, /syntax error/);
  script('console.log("a\nb");', '', 1, /syntax error/);
  for (const bad of ['\\u{}', '\\u{110000}', '\\u123', '\\x0Z', '\\x']) {
    script('console.log("' + bad + '");', '', 1, /^hello\.js:1:14: syntax error/);
  }
  script(String.raw`console.log("\07");`, '', 2, /unsupported/);
  script(Buffer.from([34, 0xff, 34]), '', 1, /^hello\.js:1:2: invalid UTF-8/);
  const twice = n => 'function twice(x){return x+x;}console.log(' + 'twice('.repeat(n) +
    '"x"' + ')'.repeat(n) + ');';
  script(twice(14), 'x'.repeat(16384) + '\n');
  script(twice(15), '', 3, /resource limit: string/);
  const invert = 'function invert(flag) { return !flag; }';
  script('console.log(invert(false));console.log(invert(invert(false)));' + invert, 'true\nfalse\n');
  script('function id(x){return x;} function f(x){return id(2)*x+!0;} console.log(f(3));', '7\n');
  script('function f(x){return g(x);} function g(y){return x;} console.log(f(true));',
    '', 1, /referenceError/);
  script('console.log(unknown(false));', '', 1, /referenceError/);
  script('console.log(true);function f(x){return !x;', '', 1, /syntax error/);
  script('function f(x){return !x}', '', 2, /explicit semicolon/);
  script('function f(x){return x;}console.log(f);', '', 2, /unsupported/);
  script('console.log(true);return false;', '', 1, /syntax error/);
  script('function f(x){return/*\n*/!x;} console.log(f(false));', '', 2, /unsupported/);
  script('function f(x){return f(x);} console.log(f(true));', '', 3, /execution limit/);
  script('#!lemma\n/* intro */ console.log(1 /* + 8 */ + 2); // tail', '3\n');
  for (const end of ['\n', '\r', '\r\n', '\u2028', '\u2029']) {
    script('#!lemma' + end + 'console.log(4);// ignored' + end + 'console.log(5);', '4\n5\n');
    script('// comment' + end + '#!', '', 1, /^hello\.js:2:1: syntax error/);
  }
  script('console.log(3); /*', '', 1, /unterminated block comment/);
  script('console.log((1 + 2) * 3);', '9\n');
  script('console.log(3 * 4);\nconsole.log(5 + 6);\n', '12\n11\n');
  script(' console\t. log (0);\r\nconsole.log(17*2+3*4);', '0\n46\n');
  script(' \r\n\t', '');
  script('console.log(1);\nconsole.log(1 + );', '', 1, /^hello\.js:2:17: syntax error/);
  script('console.log(1);\r\nconsole.log(2;', '', 1, /^hello\.js:2:14: syntax error/);
  script('console.log(1);)', '', 1, /^hello\.js:1:16: syntax error/);
  script('console.log(1);\nconsole.log(2 - 1);', '', 2, /^hello\.js:2:15: unsupported/);
  script('console.log(1);\rconsole.warn(2);', '', 2, /^hello\.js:2:9: unsupported/);
  script('console.log(1)\nconsole.log(2);', '', 2, /^hello\.js:2:1: unsupported/);
  script('console.log(1) console.log(2);', '', 1, /^hello\.js:1:16: syntax error/);
  script('console.log(1000000000);', '', 2, /^hello\.js:1:13: unsupported/);
  script('console.log(999999999);', '999999999\n');
  script('console.log(999999999 * 999999999);', '', 2, /unsupported.*safe integer/);
  script(Buffer.concat([hello, Buffer.from([0xff])]), '', 1, /^hello\.js:2:1: invalid UTF-8/);
  script(' '.repeat(4097), '', 3, /limit/);
  script('console.log(134217728*67108863+134217727);', '9007199254740991\n');
  script('console.log(1);console.log(134217728*67108864);', '', 2, /unsupported.*safe integer/);
  script(' '.repeat(4096), '');
  script('console.log(' + '('.repeat(2040) + '7' + ')'.repeat(2040) + ');', '7\n');
  script('console.log(' + '('.repeat(4084), '', 1, /^hello\.js:1:4097: syntax error/);
  // 2,040 binary operations take 8,163 steps in a 4,096-byte file.
  const dense = 'console.log(' + '1+'.repeat(2040) + '1);\n';
  assert.equal(Buffer.byteLength(dense), 4096);
  script(dense, '2041\n');
  script(dense + '\n', '', 3, /limit/);
  script('console.log(7);'.repeat(273), '7\n'.repeat(273));

  // 128 independent small integer results. No eval or shell interpolation.
  const values = [0n, 1n, 3n, 99n];
  for (const a of values) {
    let source = '', expected = '';
    for (const b of values) for (const c of values) {
      source += 'console.log(' + a + '+' + b + '*' + c + ');\n';
      source += 'console.log((' + a + '+' + b + ')*' + c + ');\n';
      expected += String(a + b * c) + '\n' + String((a + b) * c) + '\n';
    }
    script(source, expected);
  }
  run(['run', 'missing.js'], 66, '', /^missing\.js: /);
  run([], 64, '', 'usage: lemma run FILE\n');
});
