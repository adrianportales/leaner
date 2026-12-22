"""Render the Test262 snapshot for Markdown and the offline explorer."""
import json
from pathlib import Path


def chart(summary):
    totals = summary["totals"]
    passed = totals.get("passed", 0)
    total = summary["variants"]
    executed = total - totals.get("blocked", 0)
    svg = ['''<svg xmlns="http://www.w3.org/2000/svg" width="920" height="408" viewBox="0 0 920 408"
 role="img" aria-labelledby="title desc">
<title id="title">lemmajs · Test262 coverage</title>
<desc id="desc">Counts of executed variants by result and blocked variants by missing capability. Each group uses its own scale.</desc>
<rect width="920" height="408" rx="14" fill="#f6f8fa"/>
<g font-family="system-ui,sans-serif" fill="#193245">
<text x="32" y="40" font-size="23" font-weight="700">lemmajs / Test262</text>''']

    def text(x, y, label, size=15, weight=400, anchor="start"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{label}</text>')

    text(888, 39, f"{summary['files']:,} files   /   {total:,} variants", 16, 500, "end")
    text(32, 84, f"{passed:,} passed   ·   {passed / total:.4%} of the full inventory", 24, 700)
    text(32, 125, f"EXECUTED   /   {executed:,}", 13, 700)
    text(480, 125, f"BLOCKED   /   {total - executed:,}", 13, 700)

    def bars(x, items, scale):
        for i, (label, count, color) in enumerate(items):
            y = 155 + 52 * i
            text(x, y, label)
            text(x + 400, y, f"{count:,}", 15, 600, "end")
            for width, fill in [(400, "#dfe7ee"), (400 * count / max(scale, 1), color)]:
                svg.append(f'<rect x="{x}" y="{y + 8}" rx="4" width="{width:.2f}" height="10" fill="{fill}"/>')

    bars(32, [(label, totals.get(key, 0), color) for label, key, color in [
        ("Passed", "passed", "#00856f"), ("Unsupported", "unsupported", "#cc811b"),
        ("Failed", "failed", "#c04941"), ("Runner error", "error", "#9645a5")]], executed)
    bars(480, [(k.capitalize(), v, "#5277bb") for k, v in sorted(
        summary["blockers"].items(), key=lambda pair: -pair[1])], total - executed)
    text(32, 371, f"Parse only   /   {summary['parser'].get('accepted', 0):,} accepted   ·   "
         f"{summary['parser'].get('limit', 0):,} over limit   ·   parser results do not count as passes", 14)
    text(32, 393, f"Test262 {summary['test262'][:12]}   /   lemmajs {summary['lemma'][:12]}   /   Each column uses its own total.", 13)
    return "\n".join(svg + ["</g></svg>\n"])


def render(out, summary, rows, history):
    svg = chart(summary)
    (out / "coverage.svg").write_text(svg)
    template = Path(__file__).with_name("explorer.html").read_text()
    fields = ("path", "mode", "status", "reason", "parser", "features")
    data = [[row[k] for k in fields] for row in rows]
    payload = json.dumps([summary, history, data], separators=(",", ":")).replace("<", "\\u003c")
    (out / "index.html").write_text(template.replace("<!--chart-->", svg).replace("/*payload*/", payload))
