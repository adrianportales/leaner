import json
import tempfile
import unittest
from pathlib import Path
from xml.etree import ElementTree

from report import feature_groups, render
from suite import summarize


def variant(status, path="test/built-ins/Object/keys/a.js", mode="strict", flags=(), features=()):
    return dict(path=path, mode=mode, flags=flags, features=features,
                status=status, reason="diagnostic", parser="accepted")


class ReportTests(unittest.TestCase):
    def test_raw_and_harness_results_remain_separate(self):
        summary = summarize("pin", [variant("passed", mode="raw"), variant("passed", mode="sloppy"),
                                    variant("blocked", mode="strict")])
        self.assertEqual(summary["modes"], {
            "raw": {"passed": 1}, "sloppy": {"passed": 1}, "strict": {"blocked": 1},
        })

    def test_feature_sources_and_overlap(self):
        row = variant("blocked", mode="module", flags=["module", "async"],
                      features=["Object.is", "Object.is", "async-functions"])
        self.assertCountEqual(feature_groups(row), ["Async", "Functions", "Modules", "Object"])
        self.assertIn("Object", feature_groups(variant("blocked")))
        self.assertIn("Modules", feature_groups(variant("blocked", features=["dynamic-import"])))
        self.assertIn("Async", feature_groups(variant("blocked", features=["async-iteration"])))
        self.assertNotIn("Array", feature_groups(variant("blocked", "test/built-ins/ArrayBuffer/a.js")))
        self.assertEqual(feature_groups(variant("blocked", "test/built-ins/Reflect/set/a.js")),
                         ["Proxy & Reflect"])
        self.assertEqual(feature_groups(variant("passed", "test/language/asi/a.js")), ["Other"])

    def test_chart_and_explorer_share_three_outcomes(self):
        rows = [variant(status, features=["Object.is"]) for status in
                ("passed", "failed", "error", "unsupported", "blocked")]
        summary = summarize("pin", rows)
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            render(out, summary, rows, [])
            svg = (out / "coverage.svg").read_text(encoding="utf-8")
            html = (out / "index.html").read_text(encoding="utf-8")
        self.assertIn(svg, html)
        labels = list(ElementTree.fromstring(svg).itertext())
        for label in ("Pass", "Fail", "Unsupported", "Object"):
            self.assertIn(label, labels)
        payload = html.split('<script id="data" type="application/json">')[1].split("</script>")[0]
        view, _, data = json.loads(payload)
        counts = {"Pass": 1, "Fail": 2, "Unsupported": 2}
        self.assertEqual(view["totals"], counts)
        self.assertEqual(view["groups"]["Object"], counts)
        self.assertEqual(view["sections"]["built-ins"], counts)
        self.assertEqual([r[2] for r in data], ["Pass", "Fail", "Fail", "Unsupported", "Unsupported"])
        self.assertEqual(summary["totals"]["error"], 1)
        self.assertEqual(rows[-1]["status"], "blocked")
