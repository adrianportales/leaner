import unittest

from suite import blocker, classify, modes, regressions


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
        self.assertEqual(blocker(dict(row, mode="strict")), "shared harness")
        self.assertEqual(blocker(dict(row, mode="module")), "module loader")
        self.assertEqual(blocker(dict(row, flags=["async"])), "async host")
        self.assertEqual(blocker(dict(row, includes=["assert.js"])), "shared harness")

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
