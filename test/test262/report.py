"""Render the Test262 snapshot for Markdown and the offline explorer."""
import json
from collections import Counter, defaultdict
from html import escape
from pathlib import Path

# Keep the runner's detailed outcomes intact for diagnostics and regression checks.
OUTCOMES = {"passed": "Pass", "failed": "Fail", "error": "Fail",
            "unsupported": "Unsupported", "blocked": "Unsupported"}
COLORS = {"Pass": "#00785d", "Fail": "#b63b3b", "Unsupported": "#62799c"}

# Match directory names and feature tags, including dotted APIs such as Object.is.
# A variant can exercise several features, but counts only once in each.
GROUPS = {
    "Array": {"array", "array-find-from-last", "array-grouping", "change-array-by-copy"},
    "Async": {"async", "async-arrow-function", "async-function", "async-functions",
              "async-generator", "async-iteration", "asyncfunction", "asyncgeneratorfunction",
              "asyncgeneratorprototype", "asynciteratorprototype", "asyncfromsynciteratorprototype",
              "await", "await-using", "for-await-of", "top-level-await", "symbol.asynciterator",
              "array.fromasync", "atomics.waitasync", "asyncdisposablestack"},
    "BigInt": {"bigint"},
    "Classes": {"class"},
    "Functions": {"function", "function-code", "arrow-function", "async-function",
                  "async-arrow-function", "async-functions", "generators", "generatorfunction"},
    "Hashbang": {"hashbang"},
    "Intl": {"intl402", "intl"},
    "Map & Set": {"map", "set", "weakmap", "weakset"},
    "Modules": {"module", "module-code", "import", "export", "dynamic-import", "json-modules",
                "abstractmodulesource", "arbitrary-module-namespace-names", "source-phase-imports",
                "top-level-await"},
    "Number": {"number", "numeric", "numeric-separator-literal"},
    "Object": {"object", "object-rest", "object-spread", "__proto__"},
    "Promise": {"promise"},
    "Proxy & Reflect": {"proxy", "reflect"},
    "RegExp": {"regexp", "legacy-regexp"},
    "String": {"string", "string-trimming"},
    "Symbol": {"symbol"},
    "Temporal": {"temporal"},
    "Typed arrays": {"typedarray", "typedarrayconstructors", "uint8array", "uint8clampedarray",
                     "uint16array", "uint32array", "int8array", "int16array", "int32array",
                     "float16array", "float32array", "float64array"},
}


def feature_groups(row):
    dirs = row["path"].lower().split("/")[1:-1]
    if "built-ins" in dirs:
        # Reflect/set is a method, not a Set test.
        dirs = dirs[:dirs.index("built-ins") + 2]
    tags = {tag.lower() for tag in row["features"]}
    keys = {row["mode"], *row["flags"], *dirs, *tags}
    keys.update(tag.split(".")[0] for tag in tags)
    for prefix in ("class", "export", "import", "promise", "regexp", "set"):
        if any(tag.startswith(prefix + "-") for tag in tags):
            keys.add(prefix)
    return [name for name, aliases in GROUPS.items() if keys & aliases] or ["Other"]


def report_data(summary, rows):
    totals = Counter()
    groups = defaultdict(Counter)
    sections = defaultdict(Counter)
    data = []
    for row in rows:
        status = OUTCOMES[row["status"]]
        names = feature_groups(row)
        totals[status] += 1
        sections[row["path"].split("/")[1]][status] += 1
        for name in names:
            groups[name][status] += 1
        data.append([row["path"], row["mode"], status, row["reason"],
                     row["parser"], row["features"], names])
    view = {key: summary[key] for key in ("files", "variants", "lemma", "test262", "parser")}
    features = {tag: [counts.get("passed", 0), sum(counts.values())]
                for tag, counts in summary["features"].items()}
    view.update(totals=totals, groups=groups, sections=sections, features=features)
    return view, data


def chart(summary):
    groups = summary["groups"]
    height = 202 + 32 * len(groups)
    svg = [f'''<svg xmlns="http://www.w3.org/2000/svg" width="920" height="{height}" viewBox="0 0 920 {height}"
 role="img" aria-labelledby="title desc">
<title id="title">lemmajs · Test262 coverage by feature</title>
<desc id="desc">Pass, Fail and Unsupported counts per feature. Bars show the percentage of each outcome within a feature. Features can overlap.</desc>
<rect width="920" height="{height}" rx="14" fill="#f6f8fa"/>
<g font-family="system-ui,sans-serif" fill="#193245" style="font-variant-numeric:tabular-nums">''']

    def text(x, y, label, size=15, weight=400, anchor="start", color="#193245"):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" font-weight="{weight}" '
                   f'text-anchor="{anchor}" fill="{color}">{escape(label)}</text>')

    total = summary["variants"]
    passed = summary["totals"]["Pass"]
    text(28, 39, "lemmajs / Test262", 23, 700)
    text(892, 38, f"{summary['files']:,} files   /   {total:,} variants", 16, 500, "end")
    text(28, 76, f"{passed / total:.4%} pass rate", 21, 700)
    columns = (548, 628, 774)
    for x, (label, color) in zip(columns, COLORS.items()):
        text(x, 75, f"{summary['totals'][label]:,}", 20, 700, "end", color)
        text(x, 117, label, 15, 700, "end", color)
    text(892, 75, f"{total:,}", 20, 700, "end")
    text(892, 117, "Total", 15, 700, "end")
    text(28, 117, "Feature", 15, 700)
    text(190, 117, "Share of variants", 14, 500)
    for i, name in enumerate(sorted(groups, key=lambda n: (n == "Other", n))):
        counts = groups[name]
        count = sum(counts.values())
        y = 146 + 32 * i
        text(28, y, name, 15, 600)
        left = 190
        for x, (label, color) in zip(columns, COLORS.items()):
            value = counts[label]
            text(x, y, f"{value:,}", 15, 500, "end", color if value else "#667583")
            if value:
                width = 270 * value / count
                svg.append(f'<rect x="{left:.2f}" y="{y - 11}" width="{width:.2f}" height="12" fill="{color}"/>')
                left += width
        text(892, y, f"{count:,}", 15, 600, "end")
    text(28, height - 39, "Features can overlap. The suite total counts each variant once.", 14)
    text(28, height - 16, f"Test262 {summary['test262'][:12]}   /   lemmajs {summary['lemma'][:12]}", 13)
    return "\n".join(svg + ["</g></svg>\n"])


def render(out, summary, rows, history):
    view, data = report_data(summary, rows)
    svg = chart(view)
    (out / "coverage.svg").write_text(svg, encoding="utf-8", newline="\n")
    template = Path(__file__).with_name("explorer.html").read_text(encoding="utf-8")
    payload = json.dumps([view, history, data], separators=(",", ":")).replace("<", "\\u003c")
    html = template.replace("<!--chart-->", svg).replace("/*payload*/", payload)
    (out / "index.html").write_text(html, encoding="utf-8", newline="\n")
