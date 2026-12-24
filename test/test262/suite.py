"""Inventory the upstream Git tree, probe Scripts and run eligible Script variants."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import yaml

from report import render

ROOT = Path("vendor/test262")
HERE = Path(__file__).parent
OUT = Path("coverage/test262")
HISTORY = HERE / "history.json"
BINS = Path(".lake/build/bin")


# Native overrides are reviewed against exactly these upstream definitions.
DEFAULTS = {
    "assert.js": "206e274ca325eb8a652e3911c3fbd090e2480d11ed7579dc17a5d17a2360ed48",
    "sta.js": "1930c54af79455c484799f43e9a28e2b2f15c40d0917c9941ca54e26db243f35",
}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def checkout():
    if not (ROOT / ".git").exists():
        raise SystemExit("Run git submodule update --init --depth 1 vendor/test262")
    pin = git("rev-parse", ":vendor/test262")
    if git("-C", ROOT, "rev-parse", "HEAD") != pin or git("-C", ROOT, "status", "--porcelain"):
        raise SystemExit("Test262 must be clean and match the pinned Git submodule")
    files = git("-C", ROOT, "ls-files", "-z", "test").split("\0")
    tests = [p for p in files if p.endswith(".js") and "_FIXTURE" not in Path(p).name]
    if not tests:
        raise SystemExit("Empty Test262 checkout")
    return pin, tests


class Sources:
    """Path requests for focused tests, byte ranges for a clean pinned inventory."""

    def __init__(self):
        self.args = []
        self.ranges = {}
        self.data = None

    def pack(self, pin, files, folder):
        helpers = git("-C", ROOT, "ls-files", "-z", "harness").split("\0")
        paths = files + [p for p in helpers if p.endswith(".js")]
        if any("\n" in path or "\r" in path for path in paths):
            raise ValueError("Line break in Git source name")
        requests = "".join(f"{pin}:{path}\n" for path in paths).encode()
        target = Path(folder) / "sources.bin"
        with target.open("w+b") as stream:
            subprocess.run(["git", "-C", ROOT, "cat-file", "--batch"], input=requests,
                           stdout=stream, check=True)
            stream.seek(0)
            for path in paths:
                header = stream.readline().split()
                if len(header) != 3 or header[1] != b"blob":
                    raise ValueError(f"Missing pinned source {path}")
                size = int(header[2])
                self.ranges[path] = (stream.tell(), size)
                stream.seek(size, 1)
                if stream.read(1) != b"\n":
                    raise ValueError(f"Invalid Git batch boundary for {path}")
        self.args = ["--sources", target]
        self.data = target.read_bytes()
        return self

    def ref(self, path):
        if self.args:
            start, size = self.ranges[path]
            return f"{start}:{size}"
        return str(ROOT / path)

    def read(self, path):
        if self.data is None:
            return (ROOT / path).read_bytes()
        start, size = self.ranges[path]
        return self.data[start:start + size]


LOCAL = Sources()


def modes(flags):
    for flag, mode in (("module", "module"), ("raw", "raw"),
                       ("onlyStrict", "strict"), ("noStrict", "sloppy")):
        if flag in flags:
            return [mode]
    return ["sloppy", "strict"]


def inventory(files, sources=LOCAL):
    loader = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
    for path in files:
        match = re.search(rb"/\*---(.*?)---\*/", sources.read(path), re.S)
        if not match:
            raise ValueError(f"Missing Test262 metadata in {path}")
        meta = yaml.load(match[1], Loader=loader)
        flags = meta.get("flags", [])
        for mode in modes(flags):
            row = dict(path=path, mode=mode, features=meta.get("features", []),
                       negative=meta.get("negative"), flags=flags, includes=meta.get("includes", []))
            yield row


def blocker(row):
    if row["mode"] == "module":
        return "module loader"
    if "async" in row["flags"]:
        return "async host"
    if row["mode"] == "raw" and row["includes"]:
        return "raw includes"
    if row["mode"] != "raw" and (row.get("negative") or {}).get("phase") == "parse":
        return "negative parse grammar"
    mode_flag = {"raw": "raw", "strict": "onlyStrict", "sloppy": "noStrict"}[row["mode"]]
    if set(row["flags"]) - {"generated", mode_flag}:
        return "host flags"
    return None


def classify(code, out, err, negative):
    if code in (2, 3):
        return "unsupported", "syntax or output" if code == 2 else "resource limit"
    if code == 0 and not err and not out:
        return ("failed", "expected exception") if negative else ("passed", "normal")
    if code == 1 and not out and re.search(rb":\d+:\d+: syntax error: ", err):
        if negative == {"phase": "parse", "type": "SyntaxError"}:
            return "passed", "parse SyntaxError"
        return "failed", "unexpected parse SyntaxError"
    if code == 1 and b": uncaught " in err:
        return "failed", "unexpected throw"
    if code in (0, 1):
        return "failed", "unexpected output or diagnostic"
    return "error", f"process exit {code}"


def classify_harness(result, negative):
    include = result.startswith("include ")
    reason = result.removeprefix("include ")
    if reason in ("unsupported", "limit"):
        if include:
            return "blocked", "harness include"
        return "unsupported", "resource limit" if reason == "limit" else "script or host"
    if reason == "internal":
        return "error", result
    if reason in ("assertion", "uncaught"):
        return "failed", result
    if result == "normal":
        return ("failed", "expected exception") if negative else ("passed", "normal")
    if reason in ("Test262Error", "Error", "EvalError", "ReferenceError", "TypeError", "RangeError", "SyntaxError", "URIError"):
        if not include and negative == {"phase": "runtime", "type": result}:
            return "passed", "runtime " + result
        return "failed", "unexpected " + result
    raise ValueError(f"Unexpected harness response {result!r}")


def harness_request(row, sources=LOCAL):
    paths = [sources.ref(row["path"])]
    for name in row["includes"]:
        if not re.fullmatch(r"(?:[\w-]+/)*[\w.-]+\.js", name):
            raise ValueError(f"Invalid harness include {name!r}")
        paths.append(sources.ref("harness/" + name))
    if any(c in str(path) for path in paths for c in "\r\n\t"):
        raise ValueError("Unsupported delimiter in Test262 path")
    return row["mode"] + "\t" + "\t".join(paths) + "\n"


def run_harness(rows, sources=LOCAL):
    if not rows:
        return []
    for name, digest in DEFAULTS.items():
        content = sources.read("harness/" + name).replace(b"\r\n", b"\n")
        if hashlib.sha256(content).hexdigest() != digest:
            raise ValueError(f"Review native overrides for changed harness/{name}")
    # One pure, fresh realm per request. Only the executable startup is shared.
    request = "".join(harness_request(row, sources) for row in rows).encode("utf-8")
    proc = subprocess.run([BINS / "test262-harness", *sources.args], input=request, capture_output=True,
                          timeout=600, check=True, env={})
    if proc.stderr:
        raise ValueError(f"Unexpected harness diagnostics {proc.stderr[:500]!r}")
    return [classify_harness(result, row["negative"])
            for row, result in zip(rows, proc.stdout.decode().splitlines(), strict=True)]


def run(row):
    reason = blocker(row)
    if reason:
        return "blocked", reason
    if row["mode"] != "raw":
        return run_harness([row])[0]
    try:
        proc = subprocess.run([BINS / "lemma", "run", ROOT / row["path"]],
                              capture_output=True, timeout=10, env={})
    except subprocess.TimeoutExpired:
        return "error", "timeout"
    return classify(proc.returncode, proc.stdout, proc.stderr, row["negative"])


def probe(rows, sources=LOCAL):
    scripts = [r for r in rows if r["mode"] != "module"]
    requests = "".join(f"{r['mode']}\t{sources.ref(r['path'])}\n" for r in scripts)
    # Probe.lean removes exactly one LF. Text-mode pipes add a CR on Windows.
    result = subprocess.run([BINS / "test262-parse", *sources.args], input=requests.encode("utf-8"),
                            stdout=subprocess.PIPE, timeout=600, check=True)
    for row, diagnostic in zip(scripts, result.stdout.decode("utf-8").splitlines(), strict=True):
        if diagnostic not in ("accepted", "syntax-error", "unsupported", "limit", "invalid-utf8"):
            raise ValueError(f"Unexpected parser response {diagnostic}")
        row["parser"] = diagnostic


def summarize(pin, rows):
    groups = defaultdict(Counter)
    by_mode = defaultdict(Counter)
    features = defaultdict(Counter)
    for r in rows:
        for tag in set(r["features"]):
            features[tag][r["status"]] += 1
        groups[r["path"].split("/")[1]][r["status"]] += 1
        by_mode[r["mode"]][r["status"]] += 1
    return dict(test262=pin, lemma=git("rev-parse", "HEAD"),
                files=len({r["path"] for r in rows}), variants=len(rows),
                totals=dict(Counter(r["status"] for r in rows)), modes=dict(by_mode),
                blockers=dict(Counter(r["reason"] for r in rows if r["status"] == "blocked")),
                reasons=dict(Counter(r["reason"] for r in rows)),
                parser=dict(Counter(r["parser"] for r in rows)), sections=dict(groups),
                features=dict(sorted(features.items())),
                passed=[r["path"] + "#" + r["mode"] for r in rows if r["status"] == "passed"])


def snapshot(summary):
    return dict(lemma=summary["lemma"], test262=summary["test262"],
                files=summary["files"], variants=summary["variants"],
                passed=len(summary["passed"]), successes=summary["passed"])


def regressions(previous, current):
    if previous["test262"] != current["test262"]:
        return ["new Test262 pin needs a reviewed snapshot"]
    errors = sorted(set(previous["successes"]) - set(current["successes"]))
    if any(previous[key] != current[key] for key in ("files", "variants")):
        errors.append("inventory changed for the same Test262 pin")
    return errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true", help="save a reviewed progress snapshot")
    args = parser.parse_args()
    pin, files = checkout()
    print(f"Test262 {pin} · {len(files):,} files", flush=True)
    with tempfile.TemporaryDirectory() as folder:
        sources = Sources().pack(pin, files, folder)
        rows = list(inventory(files, sources))
        shared = []
        for row in rows:
            row["parser"] = "not-probed"
            if row["mode"] in ("sloppy", "strict") and not blocker(row):
                shared.append(row)
            else:
                row["status"], row["reason"] = run(row)
        print(f"Running {len(shared):,} shared harness variants", flush=True)
        for row, result in zip(shared, run_harness(shared, sources), strict=True):
            row["status"], row["reason"] = result
        probe(rows, sources)
    del sources
    summary = summarize(pin, rows)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    with (OUT / "variants.jsonl").open("w") as f:
        for r in rows:
            print(json.dumps(r), file=f)
    print(f"{len(rows):,} variants", summary["totals"], flush=True)
    history = json.loads(HISTORY.read_text()) if HISTORY.exists() else []
    comparable = [h for h in history if h["test262"] == pin]
    current = snapshot(summary)
    previous = comparable[-1] if comparable else None
    problems = regressions(previous, current) if previous else []
    if not previous and not args.record:
        problems.append("missing baseline for this Test262 pin")
    if summary["totals"].get("error") or summary["totals"].get("failed") or not current["passed"]:
        problems.append("failed variants, runner errors or no passing tests")
    if previous != current:
        comparable.append(current)
    render(OUT, summary, rows, comparable)
    print(f"Report: {OUT / 'index.html'}")
    if problems:
        raise SystemExit("Test262 regression: " + ", ".join(problems))
    if args.record:
        if previous != current:
            history.append(current)
            HISTORY.write_text(json.dumps(history, indent=2) + "\n")
        (HERE / "coverage.svg").write_bytes((OUT / "coverage.svg").read_bytes())


if __name__ == "__main__":
    main()
