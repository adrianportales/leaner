import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from suite import (Sources, blocker, classify, classify_harness, harness_request, modes,
                   probe, regressions, run_harness)


class SuiteTests(unittest.TestCase):
    def test_variants(self):
        self.assertEqual(modes([]), ["sloppy", "strict"])
        self.assertEqual(modes(["module", "raw"]), ["module"])
        self.assertEqual(modes(["raw"]), ["raw"])
        self.assertEqual(modes(["onlyStrict"]), ["strict"])
        self.assertEqual(modes(["noStrict"]), ["sloppy"])

    def test_requirements(self):
        row = dict(mode="raw", flags=["raw"], includes=[])
        self.assertIsNone(blocker(row))
        self.assertIsNone(blocker(dict(row, mode="strict", flags=["onlyStrict"])))
        self.assertEqual(blocker(dict(row, mode="strict")), "host flags")
        self.assertEqual(blocker(dict(row, mode="module")), "module loader")
        self.assertEqual(blocker(dict(row, flags=["async"])), "async host")
        self.assertEqual(blocker(dict(row, includes=["assert.js"])), "raw includes")
        sloppy = dict(mode="sloppy", flags=["generated", "noStrict"], includes=["compareArray.js"])
        self.assertIsNone(blocker(sloppy))
        self.assertEqual(blocker(dict(sloppy, flags=["CanBlockIsTrue"])), "host flags")
        self.assertEqual(blocker(dict(sloppy, negative={"phase": "parse"})), "negative parse grammar")

    def test_harness_phase_and_includes(self):
        expected = dict(phase="runtime", type="ReferenceError")
        self.assertEqual(classify_harness("ReferenceError", expected)[0], "passed")
        for result in ["normal", "assertion", "TypeError", "include ReferenceError"]:
            self.assertEqual(classify_harness(result, expected)[0], "failed")
        self.assertEqual(classify_harness("ReferenceError", dict(expected, phase="parse"))[0], "failed")
        self.assertEqual(classify_harness("include unsupported", expected)[0], "blocked")
        self.assertEqual(classify_harness("limit", None)[0], "unsupported")
        with self.assertRaises(ValueError):
            classify_harness("unknown", None)
        for name in ["../escape.js", "/outside.js", "x.js\ny.js", "x.js\ty.js"]:
            with self.assertRaises(ValueError):
                harness_request(dict(path="test/x.js", includes=[name]))

    def test_pinned_source_ranges(self):
        files = ["examples/runtime/hello.js", "examples/runtime/flip.js"]
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(".")):
            sources = Sources().pack("HEAD", files, tmp)
            for path in files:
                self.assertEqual(sources.read(path), Path(path).read_bytes().replace(b"\r\n", b"\n"))
            rows = [dict(path=p, mode="sloppy") for p in files]
            probe(rows, sources)
            self.assertEqual([row["parser"] for row in rows], ["accepted", "accepted"])

    def test_default_harness_drift(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)):
            folder = Path(tmp) / "harness"
            folder.mkdir()
            (folder / "assert.js").write_text("changed")
            with self.assertRaisesRegex(ValueError, "Review native overrides"):
                run_harness([{}])

    def test_native_harness(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            folder = Path(tmp) / "harness"
            folder.mkdir()
            (folder / "one.js").write_text("let total=1;function bump(x){return total+=x;}")
            (folder / "two.js").write_text("assert.sameValue(bump(2),3);")
            (folder / "bad.js").write_text("let x=x;")
            rows = []

            def case(source, includes=(), negative=None):
                path = f"test-{len(rows)}.js"
                (Path(tmp) / path).write_text(source)
                rows.append(dict(path=path, mode="sloppy", includes=includes, negative=negative))

            expected = dict(phase="runtime", type="ReferenceError")
            case("assert.sameValue(total,3);assert.sameValue(bump(1),4);", ["one.js", "two.js"])
            case("assert.sameValue(total,1);", ["one.js"])
            case("assert.sameValue(total,4);", negative=expected)
            case("assert(1);")
            case("assert.sameValue(1,2);")
            case("assert.notSameValue(true,true);")
            case("assert.compareArray([1,2],[1,2]);")
            case("assert.compareArray([1,2],[1,3]);")
            case("let n=0;n/=0;let z=0;z*=1;let m=0;m-=1;z*=m;"
                 "assert.sameValue(n,n);assert.notSameValue(z,0);")
            case("let n=0;assert.sameValue(n+=1,1,n+=1);assert.sameValue(n,2);")
            case("if(false)assert(false);assert(true);")
            case("assert.sameValue({},{});")
            case("assert.throws(TypeError,missing);")
            case("$DONOTEVALUATE();")
            case("let x=x;", negative=expected)
            case("let x=x;", ["bad.js"], expected)
            case("let assert=1;assert(true);")
            case("const x=1;x=2;", negative=dict(phase="runtime", type="TypeError"))
            self.assertEqual([status for status, _ in run_harness(rows)], [
                "passed", "passed", "unsupported", "failed", "failed", "failed",
                "passed", "failed", "passed", "passed", "passed", "failed",
                "unsupported", "failed", "passed", "failed", "unsupported", "passed",
            ])

    def test_strict_scripts_and_throw_callbacks(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            folder = Path(tmp) / "harness"
            folder.mkdir()
            (folder / "helper.js").write_text("function sloppy(){undefined=1;}")
            cases = [
                ("assert.throws(TypeError,function(){const x=1;x=2;});", "passed"),
                ("assert.throws(ReferenceError,()=>x);let x;", "passed"),
                ("let x=0;assert.throws(ReferenceError,()=>{unknown=x+=1;});assert.sameValue(x,1);", "passed"),
                ("function f(){throw new RangeError('x');}assert.throws(RangeError,f,'message');", "passed"),
                ("assert.throws(TypeError,()=>{throw new ReferenceError();});", "failed"),
                ("assert.throws(TypeError,()=>{return 7;});", "failed"),
                ("assert.throws(TypeError,()=>{});", "failed"),
                ("assert.throws(ReferenceError,()=>Map);", "unsupported"),
                ("assert.throws(ReferenceError,()=>Array);", "failed"),
                ("assert.throws(ReferenceError,()=>Object);", "failed"),
                ("assert.throws(TypeError,()=>{assert(false);});", "failed"),
                ("assert.throws(TypeError,()=>{let []=null;},null.x);", "failed"),
                ("let TypeError=1;assert.throws(TypeError,()=>null.x);", "unsupported"),
                ("sloppy();assert.throws(TypeError,()=>{undefined=1;});", "passed"),
                ("function f(x){assert.throws(TypeError,()=>{{x+=1;let y=null.x;}});return x;}"
                 "assert.sameValue(f(3),4);", "passed"),
                ("assert.throws(TypeError,()=>{assert.throws(ReferenceError,()=>x);let y=null.x;});", "passed"),
                ("function f({}){}assert.throws(TypeError,()=>{f();});", "passed"),
                ("function f(){throw new TypeError();}assert.throws(TypeError,()=>{f();});", "passed"),
                ("assert.throws(ReferenceError,()=>{let x=x;});", "passed"),
                ("assert.throws(Error,()=>{throw new Error('boom');});", "passed"),
                ("assert.throws(Error,()=>{throw new TypeError();});", "failed"),
                ("assert.throws(EvalError,()=>{throw new EvalError();});", "passed"),
                ("let notCallable=null;assert.throws(TypeError,notCallable);", "failed"),
                ("assert.throws(ReferenceError,()=>{[Object]=[1];});", "unsupported"),
                ("assert.throws(TypeError,()=>{throw new TypeError();},unknown);", "unsupported"),
            ]
            rows = []
            for i, (source, _) in enumerate(cases):
                path = f"strict-{i}.js"
                (Path(tmp) / path).write_text(source)
                rows.append(dict(path=path, mode="strict", includes=["helper.js"], negative=None))
            strict_case = next(row for row, (source, _) in zip(rows, cases, strict=True)
                               if source.startswith("sloppy();"))
            rows.append(dict(strict_case, mode="sloppy"))
            results = run_harness(rows)
            for (source, expected), (status, reason) in zip(cases, results[:-1], strict=True):
                with self.subTest(source=source):
                    self.assertEqual(status, expected, reason)
            self.assertEqual(results[-1], ("failed", "assertion"))

    def test_exception_handlers_and_constructor_identity(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            cases = [
                ("class E extends TypeError {}let x=new E('failed');assert.sameValue(x.message,'failed');"
                 "assert.sameValue(x.name,'TypeError');assert(x instanceof E);assert(x instanceof TypeError);"
                 "assert(x instanceof Error);assert.throws(E,()=>{throw x;});", "passed"),
                ("class E extends Error {}assert.throws(Error,()=>{throw new E();});", "failed"),
                ("class E extends Error {}assert.throws(TypeError,()=>E());", "passed"),
                ("assert.throws(ReferenceError,()=>new E());class E extends Error {}", "passed"),
                ("function E(){}assert.throws(E,()=>{throw new E();});", "passed"),
                ("function E(){}function F(){}assert.throws(E,()=>{throw new F();});", "failed"),
                ("function TypeError(){}assert.throws(TypeError,()=>null.x);", "failed"),
                ("function E(){}assert.throws(E,()=>{throw 'E';});", "failed"),
                ("function E(){throw new URIError();}assert.throws(URIError,()=>new E());", "passed"),
                ("function E(m){this.message=m;}let x=new E(7);try{throw x;}catch(e){"
                 "assert.sameValue(e,x);assert.notSameValue(e,new E(7));assert.sameValue(e.constructor,E);"
                 "assert.sameValue(e.message,7);assert(e instanceof E);}", "passed"),
                ("assert.throws(TypeError,()=>{try{throw new TypeError();}catch{}});", "failed"),
                ("assert.throws(RangeError,()=>{try{throw new TypeError();}finally{throw new RangeError();}});", "passed"),
                ("assert.throws(TypeError,()=>{try{null.x;}catch(e){throw e;}});", "passed"),
                ("let x=0;try{missing;}catch(e){x+=1;assert.sameValue(e.constructor,ReferenceError);}"
                 "finally{x+=1;}assert.sameValue(x,2);", "passed"),
                ("function f(x){try{try{throw null;}catch({y}){}}catch(e){return x;}}"
                 "assert.sameValue(f(3),3);", "passed"),
                ("function E(){}function F(){}let C=E;assert.throws(C,()=>{throw new E();},C=F);", "passed"),
                ("function E(){}let C=E;assert.throws(C,()=>{throw new C();});", "passed"),
                ("try{assert(false);}catch(e){assert(e instanceof Test262Error);}", "passed"),
                ("assert.throws(Test262Error,()=>{assert.compareArray([],[1]);});", "passed"),
                ("assert.throws(Test262Error,()=>{assert.throws(TypeError,()=>{});});", "passed"),
                ("try{assert(false);}catch(e){throw e;}", "failed"),
                ("let f=null;let x=0;try{assert.throws(TypeError,f,x=1);}catch(e){"
                 "assert.sameValue(e.constructor,Test262Error);}assert.sameValue(x,1);", "passed"),
                ("try{Map();}catch{}", "unsupported"),
                ("try{Array();}catch{}", "passed"),
                ("try{Object();}catch{}", "passed"),
                ("assert.throws(Test262Error,()=>{throw new Test262Error('test');});", "passed"),
            ]
            rows = []
            for i, (source, _) in enumerate(cases):
                path = f"catch-{i}.js"
                (Path(tmp) / path).write_text(source)
                rows.append(dict(path=path, mode="strict", includes=[], negative=None))
            negative = dict(phase="runtime", type="Test262Error")
            self.assertEqual(classify_harness("Test262Error", negative)[0], "passed")
            self.assertEqual(classify_harness("assertion", negative)[0], "failed")
            self.assertEqual(classify_harness("include Test262Error", negative)[0], "failed")
            for (source, expected), (status, reason) in zip(cases, run_harness(rows), strict=True):
                with self.subTest(source=source):
                    self.assertEqual(status, expected, reason)

    def test_class_state_across_includes(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            folder = Path(tmp) / "harness"
            folder.mkdir()
            (folder / "base.js").write_text(
                "class A{n=1;#sum(x){return this.n+x;}add(x){this.n=this.#sum(x);}"
                "get #total(){return this.n;}get total(){return this.#total;}}"
                "let first=new A();let data={};let entries=[first];"
                "const capture=function(n){return function(){return n+=1;};};"
                "function make(){return class{#n=3;read(){return this.#n;}};}")
            (folder / "use.js").write_text(
                "first.add(4);const alias=data;class B extends A{constructor(){super();this.n+=1;}}"
                "Object.defineProperty(alias,'x',{value:4});Object.preventExtensions(alias);"
                "const add=first.add;const list=entries;list.push(data);"
                "Array.prototype.increment=capture(1);delete Array[Symbol.species];")
            (Path(tmp) / "after.js").write_text(
                "assert.sameValue(first.n,5);assert.sameValue(new B().n,2);assert.notSameValue(first,new A());"
                "assert.sameValue(alias,data);assert.notSameValue(data,{});assert.sameValue(first.total,5);"
                "assert(!Object.isExtensible(data));assert.sameValue(data.x,4);"
                "assert(!Object.getOwnPropertyDescriptor(data,'x').writable);"
                "assert.sameValue(list,entries);assert.compareArray(entries,[first,alias]);"
                "assert.sameValue(entries.increment(),2);assert.sameValue([].increment(),3);"
                "assert.sameValue(Array[Symbol.species],undefined);"
                "add.call(first,2);assert.sameValue(first.n,7);"
                "let C=make();assert.sameValue(new C().read(),3);")
            (Path(tmp) / "fresh.js").write_text(
                "assert.sameValue([].increment,undefined);assert.sameValue(Array[Symbol.species],Array);"
                "assert.compareArray(entries,[first]);assert.sameValue(first.n,1);assert(Object.isExtensible(data));assert(!Object.hasOwn(data,'x'));")
            rows = [dict(path="after.js", mode="strict", includes=["base.js", "use.js"], negative=None),
                    dict(path="fresh.js", mode="sloppy", includes=["base.js"], negative=None)]
            self.assertEqual([s for s, _ in run_harness(rows)], ["passed", "passed"])

    def test_private_computed_and_expression_classes(self):
        cases = [
            "let [A=class{},B=class Named{},C=class{static name(){return 7;}}]=[];"
            "assert.sameValue(A.name,'A');assert.sameValue(B.name,'Named');"
            "assert.notSameValue(C.name,'C');assert.sameValue(C.name(),7);",
            "function make(x){const C=class{inc(){return x+=1;}self(){return C;}};x+=2;return C;}"
            "let A=make(1);let a=new A();assert.sameValue(a.inc(),4);assert.sameValue(new A().inc(),5);"
            "assert.sameValue(a.self(),A);",
            "class Outer{static make(){return class{read(o){return o.#x;}};}#x=7;}"
            "const Reader=Outer.make();assert.sameValue(new Reader().read(new Outer()),7);",
            "class A{#x=1;static set(o){o.#x=effect+=1;}}let effect=0;"
            "assert.throws(TypeError,()=>A.set({}));assert.sameValue(effect,1);",
            "let key='a';class A{[key]=1;}let i=0;function get(){i+=1;return key;}"
            "let a=new A();a[get()]+=2;assert.sameValue(i,1);assert.sameValue(a.a,3);",
            "class A{#x=1;visible=2;}let {...r}=new A();assert.sameValue(r.visible,2);"
            "assert.sameValue(r['#x'],undefined);",
            "class A{#x=1;inc(){return this.#x+=1;}}let a=new A();assert.sameValue(a.inc(),2);"
            "assert.sameValue(new A().inc(),2);assert.sameValue(a['#x'],undefined);",
            "class A{#x;get x(){return this.#x;}set x(v){this.#x=v;}}let a=new A();"
            "assert.sameValue(a.x,undefined);a.x=7;assert.sameValue(a.x,7);",
            "class A{#x=1;static read(v){return v.#x;}}class B extends A{#x=2;read(){return this.#x;}}"
            "let b=new B();assert.sameValue(A.read(b),1);assert.sameValue(b.read(),2);",
            "class A{#x;static read(v){return v.#x;}}assert.throws(TypeError,()=>A.read({}));",
            "class A{static #x=2;static f(){return this.#x;}}class B extends A{}"
            "assert.sameValue(A.f(),2);assert.throws(TypeError,()=>B.f());",
            "class A{#first=this.#later;#later=2;}assert.throws(TypeError,()=>new A());",
            "class A{#x=1;static has(o){return #x in o;}}assert(A.has(new A()));"
            "assert.sameValue(A.has({}),false);assert.throws(TypeError,()=>A.has(1));",
            "let count=0;function key(){count+=1;return 'x';}class A{[key()]=5;[key()+'x'](){return this.x;}}"
            "let a=new A();let b=new A();assert.sameValue(count,2);assert.sameValue(a.xx(),5);",
            "let key='x';class A{static [key]=3;get [key](){return A[key];}set [key](v){A[key]=v;}}"
            "let a=new A();a[key]+=4;assert.sameValue(a.x,7);",
            "let x=0;class A{static n=x;[x+=1]=2;static [x+=1](){return 5;}}"
            "assert.sameValue(A.n,2);assert.sameValue(A[2](),5);assert.sameValue(new A()[1],2);",
            "let k='run';class A{[k](a){return a;}}class B extends A{[k](x){return super[k](x+1);}}"
            "assert.sameValue(new B()[k](4),5);",
            "const C=class{value=3;};assert.sameValue(C.name,'C');assert.sameValue(new C().value,3);",
            "let Inner=3;const C=class Inner{static self(){return Inner;}};"
            "assert.sameValue(C.name,'Inner');assert.sameValue(C.self(),C);assert.sameValue(Inner,3);",
            "const E=class extends Error{constructor(){super('bad');}};assert.throws(E,()=>{throw new E();});",
            "function make(){return class Item{#x=1;static read(o){return o.#x;}};}"
            "let A=make();let B=make();assert.notSameValue(A,B);assert.throws(TypeError,()=>A.read(new B()));",
            "assert.sameValue(new class{field=42;}().field,42);",
            "let key='x';let C=class{[key](){return 3;}};key='y';assert.sameValue(new C().x(),3);",
        ]
        self.check_class_cases(cases)

    def test_private_calls_and_super_writes(self):
        cases = [
            "class A{x=this.#sum(2,3);#sum(x,y){return x+y;}f(){return this.#sum;}}let a=new A();"
            "assert.sameValue(a.x,5);assert.sameValue(a.f().name,'#sum');"
            "assert.sameValue(a.f(),new A().f());",
            "class A{static x=this.#m();static #m(){return this;}static has(o){return #m in o;}"
            "static f(){return this.#m();}}class B extends A{}assert.sameValue(A.x,A);assert(A.has(A));"
            "assert(!A.has(B));assert.throws(TypeError,()=>B.f());",
            "class A{#m(){return 1;}read(){return this.#m();}}class B extends A{#m(){return 2;}"
            "other(){return this.#m();}}let b=new B();assert.sameValue(b.read(),1);"
            "assert.sameValue(b.other(),2);",
            "class A{#m(){return this;}static f(o){return o.#m(effect+=1);}}let effect=0;"
            "assert.throws(TypeError,()=>A.f({}));assert.sameValue(effect,0);",
            "class A{#m(){}set(){this.#m=effect+=1;}}let effect=0;"
            "assert.throws(TypeError,()=>new A().set());assert.sameValue(effect,1);",
            "class A{#m(){}['#m'](){}f(){return this.#m;}}let a=new A();"
            "assert.notSameValue(a.f(),a['#m']);",
            "function make(){return class{#f(){return this;}static read(o){return o.#f();}};}"
            "let A=make();let B=make();let a=new A();assert.sameValue(A.read(a),a);"
            "assert.throws(TypeError,()=>B.read(a));",
            "class A{x=2;set #v(n){this.x=n*2;return 0;}get #v(){return this.x;}f(){return this.#v+=3;}"
            "}let a=new A();assert.sameValue(a.f(),5);assert.sameValue(a.x,10);",
            "class A{static{this.#v=4;}static get #v(){return this.x;}static set #v(n){this.x=n;}"
            "static f(){return this.#v;}}assert.sameValue(A.f(),4);",
            "class A{get #v(){return 4;}write(){this.#v=3;}}"
            "assert.throws(TypeError,()=>new A().write());",
            "class A{set #v(n){}read(){return this.#v;}has(){return #v in this;}}let a=new A();"
            "assert(a.has());assert.throws(TypeError,()=>a.read());",
            "class A{get #x(){throw 2;}static has(o){return #x in o;}static read(o){return o.#x;}}"
            "assert(A.has(new A()));assert(!A.has({}));assert.throws(TypeError,()=>A.read({}));",
            "class A{get #x(){return 7;}set #x(n){throw 1;}f(){return this.#x||=missing();}}"
            "assert.sameValue(new A().f(),7);",
            "class A{#m(){return this;}get #fn(){return this.#m;}f(){return this.#fn();}}let a=new A();"
            "assert.sameValue(a.f(),a);",
            "class A{#f=this.#m;#m(x){return x+1;}run(){return this.#f(2);}}"
            "assert.sameValue(new A().run(),3);",
            "class A{#n=1;f(){this.#n(effect+=1);}}let effect=0;"
            "assert.throws(TypeError,()=>new A().f());assert.sameValue(effect,1);",
            "class A{get x(){return this.n;}set x(n){this.n=n;}}class B extends A{n=4;x=10;"
            "#f(){return super.x+=2;}run(){return this.#f();}}let b=new B();"
            "assert.sameValue(b.run(),6);assert.sameValue(b.n,6);assert.sameValue(b.x,10);",
            "class A{}class B extends A{set x(n){throw 1;}f(){return super.x=7;}}let b=new B();"
            "assert.sameValue(b.f(),7);assert.sameValue(b.x,7);",
            "class A{get x(){return 1;}}class B extends A{x=3;f(){super.x=4;}}"
            "assert.throws(TypeError,()=>new B().f());",
            "class A{static n=2;}class B extends A{static inc(){return super.n+=1;}}class C extends B{}"
            "assert.sameValue(C.inc(),3);assert.sameValue(C.n,3);assert.sameValue(B.n,2);"
            "assert.sameValue(A.n,2);",
            "class A{static set x(n){this.n=n;}}class B extends A{static{super.x=5;}}"
            "assert.sameValue(B.n,5);",
            "class A{static x=1;}class B extends A{static set x(n){throw 1;}static f(){super.x=4;}}"
            "assert.throws(TypeError,()=>B.f());",
            "let order='';function key(){order+='k';return 'x';}function rhs(){order+='r';return 4;}"
            "class A{get x(){order+='g';return 2;}set x(n){order+='s';this.y=n;}}"
            "class B extends A{f(){return super[key()]+=rhs();}}let b=new B();"
            "assert.sameValue(b.f(),6);assert.sameValue(order,'kgrs');assert.sameValue(b.y,6);",
            "class A{}class B extends A{x=4;f(){return super.x??=7;}}let b=new B();"
            "assert.sameValue(b.f(),7);assert.sameValue(b.x,7);",
            "class A{get x(){return 0;}}class B extends A{f(){return super.x&&=missing();}}"
            "assert.sameValue(new B().f(),0);",
            "class A{}class B extends A{constructor(){super.x=effect+=1;super();}}let effect=0;"
            "assert.throws(ReferenceError,()=>new B());assert.sameValue(effect,0);",
            "class A{#m(){return 1;}static make(){return class{read(o){return o.#m();}};}}"
            "let R=A.make();assert.sameValue(new R().read(new A()),1);",
            "class Base{constructor(o){return o;}}class B extends Base{#x=3;#m(){return this.#x;}"
            "get #y(){return this.#m();}static read(o){return o.#y;}}const a={};const b=new B(a);"
            "assert.sameValue(a,b);assert.sameValue(B.read(a),3);assert.throws(TypeError,()=>B.read({}"
            "));assert.throws(TypeError,()=>new B(a));",
            "class Base{constructor(o){return o;}}class B extends Base{#m(){}"
            "static has(o){return #m in o;}}let a=new B({});let {...b}=a;assert(B.has(a));"
            "assert(!B.has(b));assert.notSameValue(a,b);assert.throws(TypeError,()=>new B(a));",
            "class A{static #x=1;static get #y(){return this.#x;}static set #y(n){this.#x=n;}"
            "static f(){return this.#y+=1;}}class B extends A{}assert.sameValue(A.f(),2);"
            "assert.throws(TypeError,()=>B.f());",
            "class A{set x(n){throw new RangeError();}}class B extends A{f(){super.x=1;}}"
            "assert.throws(RangeError,()=>new B().f());",
        ]
        self.check_class_cases(cases)

    def test_refused_writes_and_private_installation(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            rows = []
            for i, expr in enumerate(["o.x=4", "o.y=4", "delete o.x"]):
                for mode in ("sloppy", "strict"):
                    source = "const o=Object.freeze({x:1});"
                    if mode == "strict":
                        source += f"assert.throws(TypeError,()=>{{{expr};}});"
                    else:
                        source += expr + ";"
                    source += "assert.sameValue(o.x,1);assert(!Object.hasOwn(o,'y'));"
                    path = f"refused-{i}-{mode}.js"
                    (Path(tmp) / path).write_text(source)
                    rows.append(dict(path=path, mode=mode, includes=[], negative=None))
            # The pinned suite includes the nonextensible-applies-to-private proposal.
            for i, member in enumerate(["#x;", "#x(){}", "get #x(){}"]):
                source = ("class A{constructor(o){return o;}}class B extends A{" + member + "}"
                          "const obj=Object.preventExtensions({});assert.throws(TypeError,()=>new B(obj));")
                path = f"private-{i}.js"
                (Path(tmp) / path).write_text(source)
                rows.append(dict(path=path, mode="strict", includes=[], negative=None))
            for row, (status, reason) in zip(rows, run_harness(rows), strict=True):
                with self.subTest(**row):
                    self.assertEqual(status, "passed", reason)

    def test_descriptors_and_detached_calls(self):
        cases = [
            "const o={x:1};let a=o;a.x+=2;a.y=4;assert.sameValue(o.x,3);assert.sameValue(o.y,4);",
            "const o={};assert.sameValue(Object.defineProperty(o,'x',{value:2}),o);"
            "const d=Object.getOwnPropertyDescriptor(o,'x');assert.sameValue(d.value,2);"
            "assert(!d.writable);assert(!d.configurable);assert(!d.enumerable);",
            "const o={x:1};let d=Object.getOwnPropertyDescriptor(o,'x');assert(d.writable);"
            "assert(d.enumerable);assert(d.configurable);d.value=8;assert.sameValue(o.x,1);"
            "assert.sameValue(Object.getOwnPropertyDescriptor(o,'y'),undefined);",
            "let o={};Object.defineProperty(o,'x',{value:3,writable:true});"
            "Object.defineProperty(o,'x',{value:4,writable:false});assert.sameValue(o.x,4);"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{value:3}));",
            "const o={};Object.defineProperty(o,'x',{value:1});Object.defineProperty(o,'x',{value:1});"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{configurable:true}));"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{enumerable:true}));",
            "let o={};assert.throws(TypeError,()=>Object.defineProperty(o,'x',{get:4}));"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{get:undefined,value:2}));"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',null));",
            "function read(){return this.n;}function write(v){this.n=v;}let o={n:1};"
            "Object.defineProperty(o,'x',{get:read,set:write});assert.sameValue(o.x+=3,4);"
            "assert.sameValue(o.n,4);let d=Object.getOwnPropertyDescriptor(o,'x');"
            "assert.sameValue(d.get,read);assert.sameValue(d.set,write);",
            "const o={x:3};Object.defineProperty(o,'x',{get:undefined});"
            "assert.sameValue(o.x,undefined);Object.defineProperty(o,'x',{value:5});"
            "assert.sameValue(o.x,5);assert(!Object.getOwnPropertyDescriptor(o,'x').writable);",
            "let o={a:1,b:2};Object.defineProperty(o,'a',{enumerable:false});let {...rest}=o;"
            "assert.sameValue(rest.a,undefined);assert.sameValue(rest.b,2);"
            "assert.compareArray(Object.keys(o),['b']);"
            "assert.compareArray(Object.getOwnPropertyNames(o),['a','b']);",
            "let o={};Object.defineProperties(o,{x:{value:1},y:{value:2}});"
            "let ds=Object.getOwnPropertyDescriptors(o);assert.sameValue(ds.x.value,1);"
            "assert.sameValue(ds.y.value,2);",
            "let o={};assert.throws(TypeError,()=>Object.defineProperties(o,{a:{value:1},b:{set:3}}));"
            "assert(!Object.hasOwn(o,'a'));",
            "let o={x:1};assert(Object.isExtensible(o));"
            "assert.sameValue(Object.preventExtensions(o),o);assert(!Object.isExtensible(o));o.x=4;"
            "assert.sameValue(o.x,4);assert.throws(TypeError,()=>Object.defineProperty(o,'y',{}));",
            "let o={x:1};Object.seal(o);assert(Object.isSealed(o));assert(!Object.isFrozen(o));o.x=7;"
            "assert.sameValue(o.x,7);"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{configurable:true}));",
            "let o={x:1};assert.sameValue(Object.freeze(o),o);assert(Object.isFrozen(o));"
            "assert(Object.isSealed(o));assert(!Object.isExtensible(o));"
            "assert(!Object.getOwnPropertyDescriptor(o,'x').writable);",
            "let o={};Object.preventExtensions(o);assert(Object.isSealed(o));"
            "assert(Object.isFrozen(o));assert(!Object.isExtensible(1));assert(Object.isFrozen(null));"
            "assert.sameValue(Object.freeze(5),5);",
            "let n=0;function set(n2){n=n2;}const o={};Object.defineProperty(o,'x',{set:set});"
            "Object.freeze(o);o.x=4;assert.sameValue(n,4);assert(Object.isFrozen(o));",
            "class A{#x=1;inc(){return this.#x+=1;}}const a=Object.freeze(new A());"
            "assert.sameValue(a.inc(),2);assert(!Object.hasOwn(a,'#x'));",
            "class A{constructor(){Object.preventExtensions(this);}}class B extends A{x=3;}"
            "assert.throws(TypeError,()=>new B());",
            "class A{n=1;f(){return this.n;}static g(){return this;}}const a=new A();let f=a.f;"
            "let g=A.g;assert.throws(TypeError,()=>f());assert.sameValue(g(),undefined);",
            "class A{add(a,b){return a+b;}}let f=new A().add;assert.sameValue(f(3,4),7);"
            "assert.throws(TypeError,()=>new f());",
            "class A{n=3;f(y){return this.n+y;}}let f=new A().f;assert.sameValue(f.call({n:4},5),9);"
            "assert.sameValue(f.apply({n:2},[7]),9);",
            "class A{get n(){return this.x;}}class B extends A{f(){return super.n;}}let f=new B().f;"
            "assert.sameValue(f.call({x:7}),7);assert.throws(TypeError,()=>f());",
            "class A{#x=3;#m(){return this.#x;}getF(){return this.#m;}}let a=new A();let f=a.getF();"
            "assert.sameValue(f.call(a),3);assert.throws(TypeError,f);",
            "class A{n=4;f(){return this.n;}}let a=new A();let {f}=a;let b={n:5,f};"
            "assert.sameValue(b.f(),5);assert.throws(TypeError,()=>f());",
            "class A{f(){return 1;}static n=3;}let d=Object.getOwnPropertyDescriptor(A.prototype,'f');"
            "assert.sameValue(d.value,new A().f);assert(!d.enumerable);assert(d.writable);"
            "assert(d.configurable);assert(Object.hasOwn(A,'n'));assert(!Object.hasOwn(new A(),'f'));",
            "class A{get x(){return this.n;}set x(v){this.n=v;}}"
            "let d=Object.getOwnPropertyDescriptor(A.prototype,'x');let o={n:4};"
            "Object.defineProperty(o,'x',d);o.x=8;assert.sameValue(d.get.call(o),8);"
            "assert.sameValue(o.n,8);",
            "class A{get x(){return 2;}}let a=new A();Object.defineProperty(a,'x',{value:4});"
            "assert.sameValue(a.x,4);assert.sameValue(new A().x,2);",
            "let o={};Object.defineProperty(o,'x',{value:o});Object.defineProperty(o,'x',{value:o});"
            "assert.sameValue(o.x,o);assert.throws(TypeError,()=>Object.defineProperty(o,'x',{value:{}}"
            "));",
            "let o={a:1};Object.defineProperty(o,'b',{value:2,configurable:false});assert(delete o.a);"
            "assert(!Object.hasOwn(o,'a'));",
            "let o={};function read(){return 7;}Object.defineProperty(o,'x',{get:read,enumerable:true}"
            ");let {x,...r}=o;assert.sameValue(x,7);let {...a}=o;assert.sameValue(a.x,7);",
            "class A{static f(){return 3;}}let f=A.f;Object.freeze(A);"
            "assert.throws(TypeError,()=>Object.defineProperty(A,'f',{value:4}));"
            "assert.sameValue(f(),3);",
            "const o={};const p={a:2};Object.defineProperty(o,'x',{value:p,enumerable:true});"
            "assert.sameValue(o.x,p);assert.sameValue(Object.getOwnPropertyDescriptor(o,'x').value,p);",
            "class M{f(a,b){return this.n+a+b;}}const f=new M().f.bind({n:2},3);"
            "assert.sameValue(f(4),9);assert.sameValue(f.call({n:9},1),6);"
            "assert.notSameValue(f,f.bind({}));",
            "function make(n){return class{add(a,b){n+=a+b;return n;}};}let A=make(1);"
            "let f=new A().add;assert.sameValue(f(2,3),6);assert.sameValue(f(2,3),11);",
            "const o={};Object.defineProperty(o,'x',{value:1});"
            "assert.throws(TypeError,()=>Object.defineProperties(o,{a:{value:2},x:{value:3}}));"
            "assert.sameValue(o.a,2);assert.sameValue(o.x,1);",
            "const o={};Object.defineProperty(o,'x',{get:undefined});"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',{set:null}));"
            "assert.sameValue(o.x,undefined);",
            "let d=Object.getOwnPropertyDescriptor('abc',1);assert.sameValue(d.value,'b');"
            "assert(!d.writable);assert(d.enumerable);assert(!d.configurable);"
            "assert(!Object.hasOwn(false,'x'));",
            "let d=Object.getOwnPropertyDescriptor([2,3],'length');assert.sameValue(d.value,2);"
            "assert(d.writable);assert(!d.enumerable);assert(!d.configurable);"
            "assert.compareArray(Object.keys([1,2]),['0','1']);",
            "let o={x:1,y:2};let k='y';assert(delete o[k]);assert(!Object.hasOwn(o,k));"
            "assert(delete o.missing);",
            "let o={y:1,8:2,x:2,3:4};assert.compareArray(Object.keys(o),['3','8','y','x']);",
            "class A{get x(){return this.y;}}"
            "let fn=Object.getOwnPropertyDescriptor(A.prototype,'x').get;"
            "assert.sameValue(fn.name,'get x');assert.sameValue(fn.call({y:3}),3);",
            "class A{static x=1;}class B extends A{static f(){super.x=7;}}Object.freeze(A);"
            "assert.throws(TypeError,()=>B.f());assert.sameValue(A.x,1);",
            "class A{static x=1;}Object.seal(A);A.x=4;assert.sameValue(A.x,4);"
            "assert(Object.isSealed(A));assert(!Object.isFrozen(A));",
            "let Object={freeze:4};assert.sameValue(Object.freeze,4);",
        ]
        self.check_class_cases(cases)

    def test_species_and_function_expressions(self):
        cases = [
            "const p=Array.prototype;assert(Array.isArray(p));assert.sameValue(p.length,0);"
            "assert.sameValue(p.constructor,Array);assert.sameValue(Object.getPrototypeOf([]),p);"
            "assert(!(p instanceof Array));",
            "const d=Object.getOwnPropertyDescriptor(Array,'prototype');"
            "assert.sameValue(d.value,Array.prototype);assert(!d.writable);assert(!d.enumerable);"
            "assert(!d.configurable);",
            "const p=Array.prototype;let d=Object.getOwnPropertyDescriptor(p,'push');"
            "assert.sameValue(d.value,[].push);assert(d.writable);assert(d.configurable);"
            "assert(!d.enumerable);assert.sameValue(p.push.name,'push');"
            "assert.sameValue(p.push.length,1);",
            "let a=[,2];Array.prototype[0]=7;assert.sameValue(a[0],7);assert(0 in a);"
            "assert(!Object.hasOwn(a,0));assert.compareArray(a.slice(),[7,2]);"
            "delete Array.prototype[0];assert(!(0 in a));",
            "const p=Array.prototype;const push=p.push;const a=[];delete p.push;"
            "assert.sameValue(a.push,undefined);p.push=push;assert.sameValue(a.push(1),1);",
            "let a=[];let push=Array.prototype.push;assert.sameValue(push.call(a,4,7),2);"
            "assert.sameValue(Array.prototype.pop.apply(a,[]),7);assert.compareArray(a,[4]);",
            "let a={0:1,length:1};assert.sameValue(Array.prototype.push.call(a,3),2);"
            "assert.sameValue(a[1],3);assert.sameValue(a.length,2);"
            "assert.compareArray(Array.prototype.slice.call(a),[1,3]);",
            "let a={length:3,2:4};assert.sameValue(Array.prototype.reverse.call(a),a);"
            "assert.sameValue(a[0],4);assert(!Object.hasOwn(a,2));",
            "assert.throws(TypeError,()=>Array.prototype.push.call(null,1));"
            "assert.throws(TypeError,()=>Array.prototype.slice.call(undefined));",
            "assert.sameValue(Array[Symbol.species],Array);"
            "const d=Object.getOwnPropertyDescriptor(Array,Symbol.species);"
            "assert.sameValue(d.get.call(7),7);assert.sameValue(d.set,undefined);assert(!d.enumerable);"
            "assert(d.configurable);",
            "let a=[1,,3];class C{constructor(n){this.count=n;}}a.constructor={[Symbol.species]:C};"
            "const b=a.slice(1);assert(b instanceof C);assert(!Array.isArray(b));"
            "assert.sameValue(b.count,2);assert.sameValue(b.length,2);assert(!Object.hasOwn(b,0));"
            "assert.sameValue(b[1],3);",
            "class A extends Array{}const a=new A(1,2,3);assert(Array.isArray(a));"
            "assert(a instanceof A);assert(a instanceof Array);assert.sameValue(A[Symbol.species],A);"
            "const b=a.slice(1);assert(b instanceof A);assert.compareArray(b,[2,3]);",
            "class A extends Array{static get [Symbol.species](){return Array;}}const a=new A(4,5);"
            "const b=a.splice(0,1);assert(!(b instanceof A));assert.compareArray(b,[4]);"
            "assert.compareArray(a,[5]);",
            "let a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;"
            "assert.compareArray(a.slice(),[1,2]);a.constructor[Symbol.species]=3;"
            "assert.throws(TypeError,()=>a.slice());",
            "let a=[1,2];a.constructor=null;assert.throws(TypeError,()=>a.splice(0,1));"
            "assert.sameValue(a.length,2);a.constructor=undefined;assert.compareArray(a.slice(),[1,2]);",
            "let a=[1];let count=0;const C={get [Symbol.species](){count+=1;throw new RangeError();}};"
            "a.constructor=C;assert.throws(RangeError,()=>a.slice());assert.sameValue(count,1);",
            "let a=[1,2];let order='';let C={};"
            "Object.defineProperty(a,'constructor',{get:function(){order+='c';return C;}});"
            "Object.defineProperty(C,Symbol.species,{get:function(){order+='s';"
            "return function(n){order+=n;};}});let b=a.slice();assert.sameValue(order,'cs2');"
            "assert.sameValue(b[1],2);",
            "let a=[1,2];a.constructor={[Symbol.species]:function(n){a.push(n);return {};}};"
            "let b=a.splice(0,1);assert.sameValue(b.length,1);assert.sameValue(b[0],1);"
            "assert.compareArray(a,[2]);",
            "let a=[1,2];a.constructor={[Symbol.species]:function(){return Object.freeze({});}};"
            "assert.throws(TypeError,()=>a.splice(0,1));assert.compareArray(a,[1,2]);",
            "const C={};Object.defineProperty(C,Symbol.species,{value:Array});"
            "assert.sameValue(C[Symbol.species],Array);assert(Object.hasOwn(C,Symbol.species));"
            "assert.compareArray(Object.getOwnPropertyNames(C),[]);"
            "assert.sameValue(C['Symbol.species'],undefined);",
            "let f=function(a,b){return a+b;};assert.sameValue(f(2,3),5);assert.sameValue(f.name,'f');"
            "assert.sameValue(f.length,2);",
            "let f=function self(n){if(n)return self(false);return self;};assert.sameValue(f(true),f);"
            "assert.throws(ReferenceError,()=>self);",
            "const make=function(x){return function(y){x+=y;return x;};};let f=make(4);let g=make(4);"
            "assert.notSameValue(f,g);assert.sameValue(f(3),7);assert.sameValue(f(2),9);"
            "assert.sameValue(g(1),5);",
            "let o={n:3,add:function(x){return this.n+=x;}};assert.sameValue(o.add(2),5);let f=o.add;"
            "assert.sameValue(f.call(o,3),8);assert.sameValue(f.apply(o,[2]),10);",
            "const C=function Box(x){this.x=x;};C.prototype.read=function(){return this.x;};"
            "let b=new C(3);assert(b instanceof C);assert.sameValue(b.constructor,C);"
            "assert.sameValue(b.read(),3);",
            "assert.sameValue((function(n){return n*2;})(4),8);let n=0;(function(){n+=1;})();"
            "assert.sameValue(n,1);",
            "let o={};let value=1;Object.defineProperty(o,'x',{get:function(){return value;}"
            ",set:function(v){value=v;}});o.x=4;assert.sameValue(o.x,4);",
            "const f=function(){'use strict';return this;};assert.sameValue(f(),undefined);"
            "assert.sameValue(f.call(null),null);",
            "let f=function(){throw new TypeError();};assert.throws(TypeError,f);"
            "assert.throws(TypeError,function(){f();});",
            "let a=[1,2];const b=a.map(function(x,i,v){assert.sameValue(v,a);return x+i;});"
            "assert.compareArray(b,[1,3]);",
            "let a=[1,,3];let b=a.filter(function(x){return x;});assert.compareArray(b,[1,3]);"
            "assert.sameValue(b.length,2);",
            "let a=[1,,3];let s=0;a.forEach(function(v,i){s+=v+i;});assert.sameValue(s,6);",
            "let a=[1,,3];let f=function(x){a.push(4);return x;};let b=a.map(f);"
            "assert.sameValue(a.length,5);assert.sameValue(b.length,3);assert(!Object.hasOwn(b,1));",
            "let a=[1,2];const C=function(n){this.size=n;};a.constructor={[Symbol.species]:C};"
            "let x=a.map(function(v){return v*2;});assert(x instanceof C);assert.sameValue(x.size,2);"
            "assert.sameValue(x[1],4);assert(!Object.hasOwn(x,'length'));"
            "let y=a.filter(function(v){return v;});assert.sameValue(y.size,0);"
            "assert.sameValue(y[1],2);",
            "let a=[,1];let b=a.concat([2,,3],4);assert.compareArray(b,[undefined,1,2,undefined,3,4]);"
            "assert(!Object.hasOwn(b,0));assert(!Object.hasOwn(b,3));assert.sameValue(a.length,2);",
            "class A extends Array{}const a=new A(1,2);const b=a.concat(3);assert(b instanceof A);"
            "assert.compareArray(b,[1,2,3]);",
            "let a=[1];let b=[2];Object.defineProperty(a,0,{get:function(){b.push(3);return 1;}});"
            "assert.compareArray(a.concat(b),[1,2,3]);",
            "let a=[1,2];let C=function(n){this.size=n;};a.constructor={[Symbol.species]:C};"
            "let b=a.concat([3]);assert(b instanceof C);assert.sameValue(b.size,0);"
            "assert.sameValue(b.length,3);assert.sameValue(b[2],3);",
            "let a=[1];let order='';a.constructor={get [Symbol.species](){order+='s';"
            "return function(n){order+=n;};}};let b=a.concat();assert.sameValue(order,'s0');"
            "assert.sameValue(b[0],1);",
            "let a=[1];let n=0;Object.defineProperty(a,'constructor',{get:function(){n+=1;"
            "throw new TypeError();}});assert.throws(TypeError,()=>a.map(null));assert.sameValue(n,0);"
            "assert.throws(TypeError,()=>a.concat());assert.sameValue(n,1);",
            "let d={get [Symbol.species](){return Array;}};assert.sameValue(d[Symbol.species],Array);"
            "assert.compareArray(Object.getOwnPropertySymbols(d),[Symbol.species]);"
            "assert.compareArray(Object.keys(d),[]);",
            "const old=Array.prototype.push;Array.prototype.push=function(n){return this.length+n;};"
            "assert.sameValue([1].push(4),5);Array.prototype.push=old;assert.sameValue([1].push(4),2);",
            "class A extends Array{constructor(x,y){super(x,y);this.n=3;}}let a=new A(2,4);"
            "assert.sameValue(a.n,3);assert.sameValue(a[1],4);"
            "assert.sameValue(Object.getPrototypeOf(A.prototype),Array.prototype);"
            "assert.sameValue(Object.getPrototypeOf(A),Array);",
            "let a=[1,2];let ctx={n:0};a.forEach(function(x){this.n+=x;},ctx);"
            "assert.sameValue(ctx.n,3);",
            "let a=[1,2,3];let b=a.map(function(x,i){delete a[1];return x*2;});"
            "assert(!Object.hasOwn(b,1));assert.sameValue(b[2],6);",
            "let C=function(n){this.size=n;};let a=[2];a.constructor={[Symbol.species]:C};"
            "const b=a.slice();assert.sameValue(b.size,1);assert.sameValue(b.length,1);"
            "assert.sameValue(b[0],2);",
            "let a=[1,2];a.constructor={[Symbol.species]:function(){return Object.freeze({});}};"
            "assert.throws(TypeError,()=>a.map(function(x){return x;}));",
            "let x=2;let f=function(a,b=x){return a+b;};x=5;assert.sameValue(f(2),7);"
            "assert.sameValue(f.length,1);",
            "const o={x:2};let f=function(a,b){return this.x+a+b;};let bound=f.bind(o,3);"
            "assert.sameValue(bound(4),9);",
            "let C=function(){this.x=3;};let o=new C();"
            "assert.sameValue(Object.getPrototypeOf(o),C.prototype);assert.sameValue(o.x,3);",
            "const make=function(){let v=1;return {get:function(){return v;},set:function(n){v=n;}};};"
            "let o=make();o.set(6);assert.sameValue(o.get(),6);",
            "let f=function(){throw new RangeError();};assert.throws(RangeError,()=>[1].filter(f));",
            "let a=[1,2];let o={};Object.defineProperty(o,Symbol.species,{value:function(n){a.length=1;"
            "return [];}});a.constructor=o;let b=a.slice();assert.sameValue(b.length,2);"
            "assert(!Object.hasOwn(b,1));",
            "let a=[];Object.defineProperties(a,{[Symbol.species]:{value:7}});"
            "assert.sameValue(a[Symbol.species],7);"
            "assert.sameValue(Object.getOwnPropertyDescriptors(a)[Symbol.species].value,7);",
            "let f=function strict(){'use strict';strict=4;};assert.throws(TypeError,f);"
            "assert.throws(TypeError,()=>{f.caller=1;});assert.throws(TypeError,()=>f.arguments);",
            "const C=function(){};const d=Object.getOwnPropertyDescriptor(C,'prototype');"
            "assert(!d.configurable);assert(d.writable);assert(!d.enumerable);",
            "const f=function(a,b){};const d=Object.getOwnPropertyDescriptor(f,'length');"
            "assert.sameValue(d.value,2);assert(!d.writable);assert(d.configurable);"
            "assert(!d.enumerable);",
            "const d=Object.getOwnPropertyDescriptor(Array.prototype,'map');"
            "assert.sameValue(d.value.length,1);assert.sameValue(d.value.name,'map');"
            "assert.sameValue([].map,d.value);",
            "let a=[1,2];Object.defineProperty(Array,Symbol.species,{value:function(n){this.size=n;}});"
            "let b=a.slice();assert(!Array.isArray(b));assert.sameValue(b.size,2);"
            "assert.sameValue(b[1],2);",
            "const o={get length(){this.seen=1;return 3;},0:'a',2:'b'};"
            "const b=Array.prototype.slice.call(o);assert.sameValue(o.seen,1);"
            "assert.sameValue(b.length,3);assert(!Object.hasOwn(b,1));",
            "let n=0;const a=[1,2];"
            "a.constructor={[Symbol.species]:function(){return {set length(v){n=v;}};}};"
            "let b=a.slice();assert.sameValue(n,2);assert.sameValue(b[0],1);",
            "let a=[1,2];"
            "a.constructor={[Symbol.species]:function(){return {set length(v){throw new RangeError();}}"
            ";}};assert.throws(RangeError,()=>a.splice(0,1));assert.compareArray(a,[1,2]);",
            "let a=[1,,[2,,[3]]];let b=a.flat(2);assert.compareArray(b,[1,2,3]);"
            "assert.compareArray(a.flat(0),[1,a[2]]);assert.sameValue(a.flat()[2],a[2][2]);",
            "let a=[1,,3];let b=a.flatMap(function(v,i){return [v,,i];});"
            "assert.compareArray(b,[1,0,3,2]);",
            "class C extends Array{}let a=new C(1,2);assert(a.flat() instanceof C);"
            "assert(a.flatMap(function(x){return x;}) instanceof C);",
            "let a=[[3]];const C=function(n){this.n=n;};a.constructor={[Symbol.species]:C};"
            "let b=a.flat();assert(b instanceof C);assert.sameValue(b.n,0);assert.sameValue(b[0],3);"
            "assert(!Object.hasOwn(b,'length'));",
            "let count=0;let a=[1,2];let b=a.flatMap(function(v){count+=1;return [[v]];});"
            "assert.sameValue(count,2);assert.sameValue(b[0][0],1);assert.sameValue(b[1][0],2);",
            "const x=[1,2];Object.defineProperty(x,0,{get:function(){delete x[1];return 3;}});"
            "assert.compareArray([x,4].flat(),[3,4]);",
            "const C={a:1,[Symbol.species]:Array};const {a,...copy}=C;"
            "assert.sameValue(copy[Symbol.species],Array);assert(!Object.hasOwn(copy,'a'));",
            "const C=function(n){this.n=n;};let a=[1,2];a.constructor={[Symbol.species]:C.bind(null)};"
            "let b=a.map(function(v){return v;});assert(b instanceof C);assert.sameValue(b.n,2);",
        ]
        self.check_class_cases(cases)

    def test_arrays_and_descriptor_getters(self):
        cases = [
            "const a=[1,2];const b=a;assert.sameValue(a,b);assert.notSameValue(a,[1,2]);"
            "assert(Object.is(a,b));assert(!Object.is(a,[]));",
            "const a=[];a[0]=a;const o={a};assert.sameValue(o.a[0],a);"
            "assert.sameValue(Object.getOwnPropertyDescriptor(a,0).value,a);",
            "let a=[1,2];let b=a;b[0]+=3;a[3]=5;assert.sameValue(a.length,4);"
            "assert(!Object.hasOwn(a,2));assert.compareArray(b,[4,2,undefined,5]);",
            "const a=[,undefined,,4,];assert.sameValue(a.length,4);assert(!Object.hasOwn(a,0));"
            "assert(Object.hasOwn(a,1));assert.compareArray(Object.keys(a),['1','3']);",
            "const a=[];a['01']=1;a['4294967295']=3;assert.sameValue(a.length,0);a['4294967294']=7;"
            "assert.sameValue(a.length,429496729*10+5);a.length=0;assert.sameValue(a['4294967295'],3);",
            "const a=[1,2,3];delete a[1];assert.sameValue(a.length,3);assert.sameValue(a[1],undefined);"
            "assert(!Object.hasOwn(a,1));a.length=1;assert(!Object.hasOwn(a,2));",
            "let a=[1];a.length='3';assert.sameValue(a.length,3);assert(!Object.hasOwn(a,1));"
            "a.length=null;assert.sameValue(a.length,0);",
            "const a=[2];assert.throws(RangeError,()=>{a.length='1.5';});"
            "assert.throws(RangeError,()=>{a.length='4294967296';});assert.sameValue(a.length,1);",
            "let a=[];Object.defineProperty(a,'2',{value:7});assert.sameValue(a.length,3);"
            "assert.sameValue(a[2],7);assert(!Object.getOwnPropertyDescriptor(a,2).enumerable);",
            "let a=[0,1,2,3];Object.defineProperty(a,'1',{configurable:false});"
            "assert.throws(TypeError,()=>Object.defineProperty(a,'length',{value:0,writable:false}));"
            "assert.sameValue(a.length,2);assert(!Object.hasOwn(a,2));"
            "assert(!Object.getOwnPropertyDescriptor(a,'length').writable);",
            "const a=[1];Object.defineProperty(a,'length',{writable:false});"
            "assert.throws(TypeError,()=>Object.defineProperty(a,'1',{value:2}));a[0]=2;"
            "assert.sameValue(a.length,1);assert.sameValue(a[0],2);",
            "let a=[1];Object.preventExtensions(a);a.length=3;"
            "assert.throws(TypeError,()=>Object.defineProperty(a,1,{value:4}));"
            "assert.sameValue(a.length,3);assert(!Object.hasOwn(a,1));",
            "const a=Object.freeze([1,2]);assert(Object.isFrozen(a));"
            "assert.throws(TypeError,()=>a.push(3));assert.throws(TypeError,()=>a.pop());"
            "assert.compareArray(a,[1,2]);",
            "const a=Array(3);assert(Array.isArray(a));assert(!Array.isArray({}));"
            "assert.sameValue(a.length,3);assert(!Object.hasOwn(a,0));"
            "assert.compareArray(new Array(2,3),[2,3]);assert.compareArray(Array.of(3),[3]);",
            "assert.throws(RangeError,()=>new Array(0+999999999*5));const a=new Array('3');"
            "assert.sameValue(a.length,1);assert.sameValue(a[0],'3');",
            "let a=[1];let b=a;assert.sameValue(b.push(2,3),3);assert.sameValue(a.pop(),3);"
            "assert.sameValue(b.shift(),1);assert.sameValue(a.unshift(4,5),3);"
            "assert.compareArray(a,[4,5,2]);",
            "let a=[1,,3,4];assert.sameValue(a.reverse(),a);assert.compareArray(a,[4,3,undefined,1]);"
            "assert(!Object.hasOwn(a,2));",
            "let a=[1,2,3];assert.sameValue(a.fill(7,1),a);assert.compareArray(a,[1,7,7]);"
            "assert.sameValue(a.copyWithin(1,0),a);assert.compareArray(a,[1,1,7]);",
            "let a=[1,,3,4];let b=a.splice(1,2,8,9,10);assert.compareArray(a,[1,8,9,10,4]);"
            "assert.sameValue(b.length,2);assert(!Object.hasOwn(b,0));assert.sameValue(b[1],3);",
            "let a=[1,2,3];assert.compareArray(a.splice(1),[2,3]);assert.compareArray(a,[1]);"
            "assert.compareArray(a.splice(),[]);",
            "let a=[1,,3];let b=a.slice(1);assert(!Object.hasOwn(b,0));assert.notSameValue(a,b);b[1]=7;"
            "assert.sameValue(a[2],3);",
            "let a=[1,2];let [...b]=a;assert.notSameValue(a,b);b[0]=3;assert.sameValue(a[0],1);"
            "let [x,...c]=b;assert.sameValue(x,3);assert.compareArray(c,[2]);",
            "let a=[1,2];function read(){this[1]=4;return 3;}Object.defineProperty(a,0,{get:read});"
            "let [x,y]=a;assert.sameValue(x,3);assert.sameValue(y,4);",
            "let a=[1,2];function get(){return 5;}Object.defineProperty(a,'1',{get:get});"
            "assert.sameValue(a.pop(),5);assert.sameValue(a.length,1);",
            "let a=[];function set(v){this.hit=v;}Object.defineProperty(a,0,{set:set});a[0]=8;"
            "assert.sameValue(a.hit,8);assert.sameValue(a.length,1);",
            "let a=[2,3];class A{add(x,y){return x+y;}}let f=new A().add;a[1]=8;"
            "assert.sameValue(f.apply(null,a),10);",
            "const a=Object.keys({x:1});assert(Array.isArray(a));a.push('y');"
            "assert.compareArray(a,['x','y']);",
            "let o={};let a=[];Object.defineProperty(o,'k',{value:a});"
            "Object.defineProperty(o,'k',{value:a});"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'k',{value:[]}));",
            "let order='';class D{get enumerable(){order+='e';return true;}"
            "get configurable(){order+='c';return true;}get value(){order+='v';return 7;}"
            "get writable(){order+='w';return true;}}const o={};Object.defineProperty(o,'x',new D());"
            "assert.sameValue(order,'ecvw');assert.sameValue(o.x,7);o.x=8;assert.sameValue(o.x,8);",
            "let called=0;function read(){called+=1;return this.n;}let d={n:5};"
            "Object.defineProperty(d,'value',{get:read});let o={};Object.defineProperty(o,'x',d);"
            "assert.sameValue(called,1);assert.sameValue(o.x,5);",
            "let o={};let d={};function read(){this.writable=true;return 3;}"
            "Object.defineProperty(d,'value',{get:read});Object.defineProperty(o,'x',d);o.x=4;"
            "assert.sameValue(o.x,4);",
            "let o={};function bad(){throw new RangeError();}let d={};"
            "Object.defineProperty(d,'value',{get:bad});"
            "assert.throws(RangeError,()=>Object.defineProperty(o,'x',d));"
            "assert(!Object.hasOwn(o,'x'));",
            "let n=0;class D{get get(){return 3;}get set(){n+=1;}}"
            "assert.throws(TypeError,()=>Object.defineProperty({},'x',new D()));assert.sameValue(n,0);",
            "let n=0;class D{get value(){return 4;}get get(){return undefined;}get set(){n+=1;}}"
            "assert.throws(TypeError,()=>Object.defineProperty({},'x',new D()));assert.sameValue(n,1);",
            "let o={};function read(){return this.x;}class D{get get(){return read;}}"
            "Object.defineProperty(o,'y',new D());o.x=4;assert.sameValue(o.y,4);",
            "let o={};let ds={a:{value:1}};function bad(){throw new SyntaxError();}"
            "Object.defineProperty(ds,'b',{get:bad,enumerable:true});"
            "assert.throws(SyntaxError,()=>Object.defineProperties(o,ds));"
            "assert(!Object.hasOwn(o,'a'));",
            "let o={};let ds={};function first(){delete this.b;return {value:2};}"
            "Object.defineProperty(ds,'a',{get:first,enumerable:true});ds.b={value:3};"
            "Object.defineProperties(o,ds);assert.sameValue(o.a,2);assert(!Object.hasOwn(o,'b'));",
            "let o={};class D{get value(){Object.preventExtensions(o);return 4;}}"
            "assert.throws(TypeError,()=>Object.defineProperty(o,'x',new D()));"
            "assert(!Object.isExtensible(o));",
            "let a=[1,2,3];class D{get value(){return '1';}}Object.defineProperty(a,'length',new D());"
            "assert.compareArray(a,[1]);",
            "let order='';const d={get value(){order+='v';return this.n;}"
            ",n:3,get enumerable(){order+='e';return true;}};let o={};Object.defineProperty(o,'x',d);"
            "assert.sameValue(o.x,3);assert.sameValue(order,'ev');"
            "assert.compareArray(Object.keys(o),['x']);",
            "const o={};let n=0;Object.defineProperties(o,{get x(){n+=1;return {get value(){return n;}}"
            ";},get y(){n+=1;return {value:n};}});assert.sameValue(o.x,1);assert.sameValue(o.y,2);",
            "let a=[];const d={get value(){a.push(1);throw new TypeError();}};"
            "assert.throws(TypeError,()=>Object.defineProperty(a,2,d));assert.compareArray(a,[1]);",
            "const d={set value(v){this.n=v;},get value(){return this.n;}};d.value=3;let o={};"
            "Object.defineProperty(o,'x',d);assert.sameValue(o.x,3);",
            "let n=0;const d={get value(){n+=1;return 2;},value:5};const o={};"
            "Object.defineProperty(o,'x',d);assert.sameValue(o.x,5);assert.sameValue(n,0);",
            "let a=[,undefined];assert(!(0 in a));assert(1 in a);assert('length' in a);"
            "assert(a instanceof Array);assert(a instanceof Object);assert(!({} instanceof Array));",
            "let a=[1,2,3];function read(){this[1]=7;return 4;}Object.defineProperty(a,0,{get:read});"
            "assert.throws(TypeError,()=>a.shift());assert.sameValue(a[1],7);",
            "let a=[1,2,3];function write(v){this[2]=v+1;}Object.defineProperty(a,0,{set:write});"
            "a.copyWithin(0,1);assert.compareArray(a.slice(1),[3,3]);",
            "let a=[1,2,3];function read(){this.length=0;return 1;}Object.defineProperty(a,0,{get:read}"
            ");let [x,y,...z]=a;assert.sameValue(x,1);assert.sameValue(y,undefined);"
            "assert.sameValue(z.length,0);",
            "const a=[1,2,3];assert.compareArray(a.slice('1'),[2,3]);a.splice('1','1');"
            "assert.compareArray(a,[1,3]);",
            "let a=[1,2];let f=a.push;assert.throws(TypeError,()=>f(3));let b=[];f.call(b,4);"
            "assert.compareArray(b,[4]);assert.compareArray(a,[1,2]);",
            "function T(n){this.size=n;}let a=Array.of.call(T,1,2);assert(a instanceof T);"
            "assert(!Array.isArray(a));assert.sameValue(a.length,2);assert.sameValue(a.size,2);"
            "assert.sameValue(a[1],2);",
            "function T(){throw new TypeError();}assert.throws(TypeError,()=>Array.of.call(T));",
            "let a=[];function T(){return a;}assert.sameValue(Array.of.call(T,1,2),a);"
            "assert.compareArray(a,[1,2]);",
            "let o={};function T(){return o;}Object.defineProperty(o,1,{value:3});"
            "assert.throws(TypeError,()=>Array.of.call(T,1,2));assert.sameValue(o[0],1);"
            "assert.sameValue(o[1],3);assert(!Object.hasOwn(o,'length'));",
            "let order='';let a=[1,2,3,4];function x(){order+='x';return 7;}function y(){order+='y';"
            "return 8;}Object.defineProperties(a,{0:{get:x},1:{get:y}});a.copyWithin(2,0,2);"
            "assert.sameValue(order,'xy');assert.compareArray(a.slice(2),[7,8]);",
            "let a=[1,2,3,4];a.copyWithin(1,0,3);assert.compareArray(a,[1,1,2,3]);",
            "let a=[1,2,3];function get(){this[2]=5;return 4;}Object.defineProperty(a,0,{get:get});"
            "let [,y,z]=a;assert.sameValue(y,2);assert.sameValue(z,5);",
            "let a=[];let o={get value(){return a;}};let x={};Object.defineProperty(x,'x',o);a.push(3);"
            "assert.sameValue(x.x,a);assert.sameValue(x.x[0],3);",
        ]
        self.check_class_cases(cases)

    def check_class_cases(self, cases):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            rows = []
            for i, source in enumerate(cases):
                path = f"member-{i}.js"
                (Path(tmp) / path).write_text(source)
                for mode in ("sloppy", "strict"):
                    rows.append(dict(path=path, mode=mode, includes=[], negative=None))
            for row, (status, reason) in zip(rows, run_harness(rows), strict=True):
                with self.subTest(**row):
                    self.assertEqual(status, "passed", reason)

    def test_classes_and_super(self):
        with tempfile.TemporaryDirectory() as tmp, patch("suite.ROOT", Path(tmp)), patch("suite.DEFAULTS", {}):
            cases = [
                ("class A{value=3;get x(){return this.value;}set x(n){this.value=n;}}"
                 "class B extends A{get twice(){return super.x*2;}}let b=new B();"
                 "assert.sameValue(b.x+=1,4);assert.sameValue(b.twice,8);"),
                ("class A{static count=0;static{this.count+=1;}constructor(){A.count+=1;}}"
                 "let a=new A();assert.sameValue(A.count,2);"),
                ("class A{get x(){return 1;}setX(){this.x=3;}}assert.throws(TypeError,()=>new A().setX());"),
                ("class A{constructor(x=4){this.x=x;}scale(y=2){this.x*=y;return this.x;}}"
                 "assert.sameValue(new A().scale(),8);"),
                ("class A{get x(){return 4;}}class B extends A{x=7;}"
                 "assert.sameValue(new B().x,7);"),
                ("class A{constructor(){this.x=1;}}class B extends A{constructor(){return super();}}"
                 "let b=new B();assert.sameValue(b.constructor,B);assert.sameValue(b.x,1);"),
                ("class A{constructor(x,y){this.x=x;this.y=y;}sum(){return this.x+this.y;}}"
                 "class B extends A{constructor(x){super(x,2);this.z=3;}sum(){return super.sum()+this.z;}}"
                 "let b=new B(4);assert.sameValue(b.sum(),9);assert(b instanceof A);assert(b instanceof B);"),
                ("class A{constructor(x){this.x=x;}set(x){this.x=x;return this;}}"
                 "class B extends A{}class C extends B{}let a=new C(1);let b=a.set(7);"
                 "assert.sameValue(a,b);assert.sameValue(a.x,7);assert.sameValue(new C(1).x,1);"),
                ("class A{static id(x){return x;}static n=4;}"
                 "class B extends A{static plus(x){return super.id(x)+this.n;}}assert.sameValue(B.plus(3),7);"),
                ("class E extends TypeError{constructor(m){super(m);this.name='Custom';}}"
                 "let e=new E('bad');assert.sameValue(e.name,'Custom');assert.sameValue(e.message,'bad');"
                 "assert(e instanceof TypeError);assert(e instanceof Error);assert.throws(E,()=>{throw e;});"),
                ("class A{}class B extends A{constructor(){this.x=1;super();}}"
                 "assert.throws(ReferenceError,()=>new B());"),
                ("class A{}class B extends A{constructor(){}}assert.throws(ReferenceError,()=>new B());"),
                ("let calls=0;class A{constructor(){calls+=1;}}class B extends A{constructor(){super();super();}}"
                 "assert.throws(ReferenceError,()=>new B());assert.sameValue(calls,2);"),
                ("class A{}class B extends A{constructor(){return 7;}}assert.throws(TypeError,()=>new B());"),
                ("class A{}class B extends A{constructor(){return {x:5};}}assert.sameValue(new B().x,5);"),
                ("class A{constructor(){throw new URIError();}}class B extends A{constructor(){super();}}"
                 "assert.throws(URIError,()=>new B());"),
                ("class A{a=2;constructor(){this.a=this.a+1;}}class B extends A{b=this.a+2;}"
                 "assert.sameValue(new B().b,5);"),
                ("class A{bad(){missing=1;}}assert.throws(ReferenceError,()=>new A().bad());"),
                ("class A{}assert.throws(TypeError,()=>A());"),
                ("class A{value(){return 1;}}class B extends A{value(){return 2;}}"
                 "assert.sameValue(new B().value(),2);"),
            ]
            rows = []
            for i, source in enumerate(cases):
                path = f"class-{i}.js"
                (Path(tmp) / path).write_text(source)
                for mode in ("sloppy", "strict"):
                    rows.append(dict(path=path, mode=mode, includes=[], negative=None))
            for row, (status, reason) in zip(rows, run_harness(rows), strict=True):
                with self.subTest(**row):
                    self.assertEqual(status, "passed", reason)

    def test_wrong_phase_and_unsupported_are_never_passes(self):
        syntax = b"file.js:1:1: syntax error: misplaced hashbang"
        expected = dict(phase="parse", type="SyntaxError")
        self.assertEqual(classify(1, b"", syntax, expected)[0], "passed")
        for negative in [None, dict(expected, phase="runtime"), dict(expected, type="TypeError")]:
            self.assertEqual(classify(1, b"", syntax, negative)[0], "failed")
        self.assertEqual(classify(0, b"", b"", expected)[0], "failed")
        self.assertEqual(classify(1, b"7", syntax, expected)[0], "failed")
        self.assertEqual(classify(2, b"", b"unsupported", expected)[0], "unsupported")
        self.assertEqual(classify(3, b"", b"limit", expected)[0], "unsupported")
        self.assertEqual(classify(-9, b"", b"", expected)[0], "error")

    def test_lost_pass_and_inventory_drift(self):
        old = dict(test262="pin", files=2, variants=2, successes=["a#raw"])
        self.assertEqual(regressions(old, old), [])
        self.assertEqual(regressions(old, dict(old, successes=["b#raw"])), ["a#raw"])
        self.assertTrue(regressions(old, dict(old, variants=1)))
