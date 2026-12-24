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
                "passed", "failed", "passed", "passed", "passed", "unsupported",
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
                ("assert.throws(ReferenceError,()=>Object);", "unsupported"),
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
            rows.append(dict(rows[11], mode="sloppy"))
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
                ("try{Object();}catch{}", "unsupported"),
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
