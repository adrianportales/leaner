import Lemma.Script.Run

open Lemma.Script

private def checkRun (s : String) (fuel : Nat := 80) (host : Host := .console) : Option Outcome :=
  (run s.toUTF8.data.toList host fuel).toOption

example : checkRun "console.log(1 + 2 * 3);\n" =
    some ⟨[.log (.ofNat 7)], .normal⟩ := by decide +kernel
example : checkRun "console.log((1 + 2) * 3);" =
    some ⟨[.log (.ofNat 9)], .normal⟩ := by decide +kernel
example : checkRun "console.log(12); console.log(1+2);" =
    some ⟨[.log (.ofNat 12), .log (.ofNat 3)], .normal⟩ := by decide +kernel
example : checkRun "console.log(0); console.log(3);" 3 =
    some ⟨[.log .zero], .exhausted⟩ := by decide +kernel
example : checkRun "console.log(0);" 3 = some ⟨[.log .zero], .normal⟩ := by decide +kernel
example : checkRun "console.log(3);" 1 .missing =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : checkRun "console.log(3);" 0 .missing = some ⟨[], .exhausted⟩ := by decide +kernel
example : checkRun "console.log(1); console.log(2+);" = none := by decide +kernel
example : checkRun "" 0 = some ⟨[], .normal⟩ := by decide +kernel

-- Round each operation in binary64. 2^53 + 1 is halfway between adjacent
-- values, so the even low bit wins at both additions.
example : checkRun "console.log(134217728*67108864+1+1);" =
    some ⟨[.log (.ofNat 9007199254740992)], .normal⟩ := by decide +kernel
example : checkRun "console.log(134217728*67108864+(1+1));" =
    some ⟨[.log (.ofNat 9007199254740994)], .normal⟩ := by decide +kernel

private def file (s : String) (fuel := defaultFuel) :=
  (runFileBytes s.toUTF8.data.toList .console fuel).toOption

private def unsupported (s : String) : Bool :=
  match parseFile s.toUTF8.data.toList with
  | .error e => e.kind == .unsupported
  | _ => false

-- Constructor resolution now depends on the runtime environment.
example : file "const x=new Date();" = none := by decide +kernel
example : unsupported "const f=()=>true;" = true := by decide +kernel
example : unsupported "const x={method(){}};" = true := by decide +kernel
example : file "(function(){})();" = some ⟨[], .normal⟩ := by decide +kernel

-- Directives affect the containing Script or function, including calls
-- made after leaving a strict callee. An escaped literal is not a directive.
example : file "'other';'use strict';unknown=1;" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "function f(){'use strict';undefined=1;}f();" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "function f(){'use strict';}f();undefined=1;" =
    some ⟨[], .normal⟩ := by decide +kernel
example : file "'use strict';function f(x){undefined=1;}f(2);" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "'use\\x20strict';undefined=1;" =
    some ⟨[], .normal⟩ := by decide +kernel
example : file "'use strict';let implements=1;" = none := by decide +kernel
example : file "function f([x]){'use strict';}" = none := by decide +kernel
example : file "'use strict';function f(x){console.log(x);return x;}missing=f(2);" =
    some ⟨[.log (.ofNat 2)], .threw .referenceError⟩ := by decide +kernel

-- Return expressions run under their handler. Normal finalizers preserve
-- a pending completion, and abrupt finalizers replace it.
example : file "function f(){try{return null.x;}catch{return 3;}finally{console.log(1);}}console.log(f());" =
    some ⟨[.log (.ofNat 1), .log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "function f(){try{throw 1;}finally{return 2;}}console.log(f());" =
    some ⟨[.log (.ofNat 2)], .normal⟩ := by decide +kernel
example : file "function f(){try{return 1;}finally{throw new URIError();}}f();" =
    some ⟨[], .threw .uriError⟩ := by decide +kernel
example : file "let x=1;try{throw 2;}catch(x){x+=3;console.log(x);}console.log(x);" =
    some ⟨[.log (.ofNat 5), .log (.ofNat 1)], .normal⟩ := by decide +kernel
example : file "try{try{throw null;}catch({x}){}finally{console.log(1);}}catch(e){console.log(e instanceof TypeError);}" =
    some ⟨[.log (.ofNat 1), .boolean true], .normal⟩ := by decide +kernel
example : file "function g(){'use strict';missing=2;}function f(x){try{g();}catch{undefined=2;return x;}}console.log(f(3));" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "function E(x){this.code=x;return 2;}try{throw new E(4);}catch(e){console.log(e.code);}" =
    some ⟨[.log (.ofNat 4)], .normal⟩ := by decide +kernel
example : file "function E(){return new RangeError();}throw new E();" =
    some ⟨[], .threw .rangeError⟩ := by decide +kernel
example : file "try{throw 1;}catch([e,e]){}" = none := by decide +kernel

-- Fields use the instance selected by the most-derived new expression.
-- Derived fields are initialized only after a successful super call.
example : file "class A{x=2;}class B extends A{y=this.x+1;}console.log(new B().y);" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "class A{}class B extends A{constructor(){this.x=missing();}}new B();" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "class A{}class B extends A{constructor(){return null;}}new B();" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "class E extends Error{constructor(x){super(x);}}console.log(new E(2).message);" =
    some ⟨[.string [50]], .normal⟩ := by decide +kernel
example : file "class A{f(){return this.x;}}class B extends A{x=3;f(){return super.f();}}console.log(new B().f());" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "class A{constructor(){super();}}" = none := by decide +kernel
example : file "class A{f(x,x){}}" = none := by decide +kernel

-- A private slot is independent of a public property with the same spelling.
example : file "class C{#x=3;['#x']=2;f(){return this.#x+this['#x'];}}console.log(new C().f());" =
    some ⟨[.log (.ofNat 5)], .normal⟩ := by decide +kernel
example : file "class A{static #x=1;static get(){return this.#x;}}class B extends A{}B.get();" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "const A=class Inner{static x=Inner;};console.log(A.x.name);" =
    some ⟨[.string [73,110,110,101,114]], .normal⟩ := by decide +kernel
example : file "let i=0;class A{static n=i;[i+=1]=2;}console.log(A.n);console.log(new A()[i]);" =
    some ⟨[.log (.ofNat 1), .log (.ofNat 2)], .normal⟩ := by decide +kernel
example : file "class A{#x;#x;}" = none := by decide +kernel
example : file "class A{read(){return this.#x;}}" = none := by decide +kernel

-- Methods are installed before fields. A private setter receives the
-- current receiver, and the assignment expression retains the RHS.
example : file "class C{x=this.#m();#m(){return 2;}}console.log(new C().x);" =
    some ⟨[.log (.ofNat 2)], .normal⟩ := by decide +kernel
example : file "class C{set #v(n){this.x=n;}f(){return this.#v=4;}}console.log(new C().f());" =
    some ⟨[.log (.ofNat 4)], .normal⟩ := by decide +kernel
example : file "class C{get #v(){return 2;}f(){this.#v=1;}}new C().f();" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "class A{set x(n){this.y=n;}}class B extends A{f(){super.x=3;}}let b=new B();b.f();console.log(b.y);" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "class A{#m(){}#m(){}}" = none := by decide +kernel
example : file "class A{static get #x(){}set #x(n){}}" = none := by decide +kernel

-- The descriptor store is shared by aliases, detached calls lose their receiver,
-- and freezing a receiver leaves its private elements writable.
example : file "let o={x:1};let a=o;a.x=4;console.log(o.x);" =
    some ⟨[.log (.ofNat 4)], .normal⟩ := by decide +kernel
example : file "let o={};Object.defineProperty(o,'x',{value:3});console.log(delete o.x);" =
    some ⟨[.boolean false], .normal⟩ := by decide +kernel
example : file "'use strict';let o={};Object.preventExtensions(o);o.x=1;" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "class C{f(){return this;}}let f=new C().f;console.log(f());" =
    some ⟨[.undefined], .normal⟩ := by decide +kernel
example : file "class C{#x=1;f(){return this.#x+=1;}}let c=Object.freeze(new C());console.log(c.f());" =
    some ⟨[.log (.ofNat 2)], .normal⟩ := by decide +kernel

-- Aliases share indexed writes. A hole is distinct from an own undefined.
example : file "let a=[];let b=a;b.push(1,3);console.log(a.length);" =
    some ⟨[.log (.ofNat 2)], .normal⟩ := by decide +kernel
example : file "let a=[,];console.log(0 in a);" =
    some ⟨[.boolean false], .normal⟩ := by decide +kernel
example : file "let a=[];a.length=undefined;" =
    some ⟨[], .threw .rangeError⟩ := by decide +kernel
example : file "let o={};Object.defineProperty(o,'x',{get value(){return 2;}});console.log(o.x);" =
    some ⟨[.log (.ofNat 2)], .normal⟩ := by decide +kernel

-- Function expressions capture their defining scope, and a custom species
-- can select a constructor before the first element is copied.
example : file "let f=function(x){return function(){return x;};};console.log(f(3)());" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "console.log(Array.isArray(Array.prototype));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "let a=[];a.constructor={[Symbol.species]:3};a.slice();" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel

-- Calls save the caller and the event prefix survives a short budget.
example : file "console.log(true);console.log(false);" 5 =
    some ⟨[.boolean true], .exhausted⟩ := by decide +kernel
example : file "function f(f){return f(true);}console.log(f(false));" =
    some ⟨[], .threw .typeError⟩ := by decide +kernel
example : file "function f(f){return f(missing);}console.log(f(false));" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "function f(f){return missing(f(true));}console.log(f(false));" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel

-- A compound read precedes its RHS, and logical assignment can skip a write.
example : file "let x=1;console.log(x+=(x=2));" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "const x=false;console.log(x&&=missing);" =
    some ⟨[.boolean false], .normal⟩ := by decide +kernel
example : file "function f(x){console.log(x);return x;}a+=f(1);let a;" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel

-- Defaults can read earlier bindings. Later bindings are still uninitialized.
example : file "let [x,y=x]=[3];console.log(y);" =
    some ⟨[.log (.ofNat 3)], .normal⟩ := by decide +kernel
example : file "let {x:y=1}={x:null};console.log(y);" =
    some ⟨[.null], .normal⟩ := by decide +kernel
example : file "let [x=y,y]=[];" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel

-- Lexical cells exist before their initializer. A shadow hides the outer
-- binding throughout the block, including during evaluation of its own RHS.
example : file "let x;console.log(x);x=true;console.log(x);" =
    some ⟨[.undefined, .boolean true], .normal⟩ := by decide +kernel
example : file "let x=true;{let x=x;}" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "const x=true;console.log(x);x=false;" =
    some ⟨[.boolean true], .threw .typeError⟩ := by decide +kernel
example : file "let x=true;{x=false;}console.log(x);" =
    some ⟨[.boolean false], .normal⟩ := by decide +kernel
example : file "let x=true;function f(y){return x;}{let x=false;console.log(f(1));}" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "function read(x){return y;}let y=read(1);" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "function f(x){x=true;let x;}" = none := by decide +kernel
example : file "function f(x){let y=x;{let x=!y;return x;}}console.log(f(false));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "const a=undefined;{let undefined=true;console.log(undefined);}console.log(a);" =
    some ⟨[.boolean true, .undefined], .normal⟩ := by decide +kernel
example : file "let x=false;function f(y){x=y;}f(true);console.log(x);" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel

-- Statement lists resume after a call or block, but not after return.
example : file "function f(x){}console.log(f(0));" =
    some ⟨[.undefined], .normal⟩ := by decide +kernel
example : file "function f(x){return;}console.log(f(1));" =
    some ⟨[.undefined], .normal⟩ := by decide +kernel
example : file "function g(x){}function f(x){g(false);return x;}console.log(f(true));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "if(1);else missing(0);" =
    some ⟨[], .normal⟩ := by decide +kernel
example : file "function f(x){if(x){return;missing(x);}return 1;}console.log(!f(true));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "function f(x){console.log(x);}f(true);console.log(false);" =
    some ⟨[.boolean true, .boolean false], .normal⟩ := by decide +kernel
example : file "function f(x){console.log(x);missing(x);}f(true);console.log(false);" =
    some ⟨[.boolean true], .threw .referenceError⟩ := by decide +kernel
example : file "function f(x){console.log(x);return x;}if(f(true))console.log(false);" =
    some ⟨[.boolean true, .boolean false], .normal⟩ := by decide +kernel

-- Both paths return, but only the selected path may read a missing name.
example : file "function f(x){if(x)return x;else return missing;}console.log(f(true));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "function f(x){if(x){return missing;}return !x;}console.log(f(0));" =
    some ⟨[.boolean true], .normal⟩ := by decide +kernel
example : file "function f(x){if(x)return missing;return x;}console.log(f(true));" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel
example : file "function f(x){if(missing)return x;else return x;}console.log(f(0));" =
    some ⟨[], .threw .referenceError⟩ := by decide +kernel

-- Strings are code units in the language, including isolated surrogates.
example : file "console.log('\\uD800');" =
    some ⟨[.string [0xd800]], .normal⟩ := by decide +kernel
example : file "console.log('a'+'🚀');" =
    some ⟨[.string [97, 0xd83d, 0xde80]], .normal⟩ := by decide +kernel
example : file "console.log('a\\\r\nb');" =
    some ⟨[.string [97, 98]], .normal⟩ := by decide +kernel
