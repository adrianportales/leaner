"""Generate the Unicode 16.0 RegExp tables for the Lean heap evaluator.

Run python3 test/javascript/generate-regexp-heap.py DIRECTORY [--check].
Place the three pinned files below in DIRECTORY before running. No network
access or nonstandard packages are used. Ordinary builds use the committed
tables. UCD and emoji data © 2024 Unicode, Inc. See the Unicode license
in the generated Lean module.

https://www.unicode.org/Public/zipped/16.0.0/UCD.zip
https://www.unicode.org/Public/emoji/16.0/emoji-sequences.txt
https://www.unicode.org/Public/emoji/16.0/emoji-zwj-sequences.txt
"""

from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / "Leaner/Source/Heap/Regexp/UnicodeData.lean"
PINS = {
    "UCD.zip": "c86dd81f2b14a43b0cc064aa5f89aa7241386801e35c59c7984e579832634eb2",
    "emoji-sequences.txt": "3fe3c77e72e8f26df302dc7d99b106c5d08fd808ef7246fb5d4502d659fe659c",
    "emoji-zwj-sequences.txt": "9423ec235474356f970a696506737e2d5d65453a67f45df66b8bbe920c3fab83",
}

# Canonical binary property names in ECMA-262 2025 Table 70.
BINARY = """
ASCII ASCII_Hex_Digit Alphabetic Any Assigned Bidi_Control Bidi_Mirrored
Case_Ignorable Cased Changes_When_Casefolded Changes_When_Casemapped
Changes_When_Lowercased Changes_When_NFKC_Casefolded Changes_When_Titlecased
Changes_When_Uppercased Dash Default_Ignorable_Code_Point Deprecated Diacritic
Emoji Emoji_Component Emoji_Modifier Emoji_Modifier_Base Emoji_Presentation
Extended_Pictographic Extender Grapheme_Base Grapheme_Extend Hex_Digit
IDS_Binary_Operator IDS_Trinary_Operator ID_Continue ID_Start Ideographic
Join_Control Logical_Order_Exception Lowercase Math Noncharacter_Code_Point
Pattern_Syntax Pattern_White_Space Quotation_Mark Radical Regional_Indicator
Sentence_Terminal Soft_Dotted Terminal_Punctuation Unified_Ideograph Uppercase
Variation_Selector White_Space XID_Continue XID_Start
""".split()

# Order defines bit positions in multicharacter property membership masks.
EMOJI = """
Basic_Emoji Emoji_Keycap_Sequence RGI_Emoji_Modifier_Sequence
RGI_Emoji_Flag_Sequence RGI_Emoji_Tag_Sequence RGI_Emoji_ZWJ_Sequence
""".split()


def rows(text):
    for line in text.splitlines():
        line = line.partition("#")[0].strip()
        if line:
            yield [part.strip() for part in line.split(";")]


def span(source):
    values = source.split("..")
    return int(values[0], 16), int(values[-1], 16)


def merge(spans):
    out = []
    for a, b in sorted(spans):
        assert 0 <= a <= b < 0x110000
        if out and out[-1][1] + 1 >= a:
            out[-1] = (out[-1][0], max(b, out[-1][1]))
        else:
            out.append((a, b))
    return out


def complement(spans):
    pos = 0
    for a, b in merge(spans):
        if pos < a:
            yield pos, a - 1
        pos = b + 1
    if pos < 0x110000:
        yield pos, 0x10FFFF


def case_tables(ucd):
    # Annex B legacy mode uses single-code-unit Default Uppercase, except
    # for a non-ASCII character mapping to ASCII. Unicode uses simple folding.
    legacy, unicode = {}, {}

    def upper(source, target):
        cp = int(source, 16)
        points = target.split()
        dst = int(points[0], 16) if len(points) == 1 else cp
        if cp > 0xFFFF or dst > 0xFFFF or cp == dst or cp >= 128 > dst:
            legacy.pop(cp, None)
        else:
            legacy[cp] = dst

    for row in ucd("UnicodeData"):
        upper(row[0], row[12])
    for cp, _, _, uc, condition, *_ in ucd("SpecialCasing"):
        if not condition:
            upper(cp, uc)
    for cp, status, dst, *_ in ucd("CaseFolding"):
        if status in ("C", "S"):
            unicode[int(cp, 16)] = int(dst, 16)

    def members(mapping):
        groups = defaultdict(list)
        for cp, dst in mapping.items():
            assert dst not in mapping
            groups[dst].append(cp)
        return {cp: sorted([*others, dst]) for dst, others in groups.items()
                for cp in [*others, dst]}

    records = []
    full = members(unicode)
    for offset, table in [(0, members(legacy)), (0x10000, full)]:
        for cp, group in sorted(table.items()):
            assert len(group) <= 4 and min(group) > 0
            expected = {cp}
            if 65 <= cp <= 90 or 97 <= cp <= 122:
                expected.add(cp ^ 32)
                if offset and (cp | 32) in (107, 115):
                    expected.add(0x212A if (cp | 32) == 107 else 0x17F)
            if cp < 128:
                assert expected == set(group)
                continue
            record = cp + offset
            for j, alt in enumerate(q for q in group if q != cp):
                record += alt << (21 * (j + 1))
            records.append(record)
    return records, {cp: min(group) for cp, group in full.items()}


def properties(ucd, directory, representatives):
    by_name = defaultdict(list)
    for file in ["PropList", "DerivedCoreProperties", "DerivedNormalizationProps",
                 "extracted/DerivedBinaryProperties", "emoji/emoji-data"]:
        for source, name, *_ in ucd(file):
            if name in BINARY:
                by_name[name].append(span(source))
    for source, name in ucd("extracted/DerivedGeneralCategory"):
        by_name[name].append(span(source))
    by_name["ASCII"] = [(0, 127)]
    by_name["Any"] = [(0, 0x10FFFF)]
    by_name["Assigned"] = list(complement(by_name["Cn"]))
    ids, names, bounds, intervals = {}, {}, [], []

    def register(label, aliases, ranges):
        pid = ids[label] = len(ids)
        for tag, alias in aliases:
            code = tag
            assert len(alias) <= 64
            for ch in alias:
                assert ord(ch) < 128
                code = code * 128 + ord(ch)
            assert code not in names or names[code] == pid
            names[code] = pid
        merged = merge(ranges)
        assert len(merged) < 2**14
        bounds.append((len(intervals) << 14) + len(merged))
        intervals.extend(a + (b << 21) for a, b in merged)

    binary_aliases = {name: [name] for name in BINARY}
    for short, long, *rest in ucd("PropertyAliases"):
        if long in binary_aliases:
            # WSpace occurs in the UCD, but Table 70 lists only "space".
            binary_aliases[long] = [a for a in [short, long, *rest] if a != "WSpace"]
    for name in BINARY:
        assert by_name[name], name
        register(name, [(1, a) for a in binary_aliases[name]], by_name[name])

    scripts = {}
    categories = {k: list(v) for k, v in by_name.items() if len(k) == 2}
    for prop, short, *other in ucd("PropertyValueAliases"):
        if prop == "gc":
            source = (["Lu", "Ll", "Lt"] if short == "LC" else
                      [k for k in categories if k.startswith(short)])
            assert source, short
            register(short, [(tag, a) for a in [short, *other] for tag in (1, 2)],
                     [pair for k in source for pair in categories[k]])
        if prop == "sc":
            scripts[short] = [short, *other]

    short_name = {alias: key for key, group in scripts.items() for alias in group}
    ranges = defaultdict(list)
    assigned = []
    for source, name in ucd("Scripts"):
        pair = span(source)
        ranges[short_name[name]].append(pair)
        assigned.append(pair)
    ranges["Zzzz"] = list(complement(assigned))
    extensions = defaultdict(list)
    overrides = []
    for source, names_list in ucd("ScriptExtensions"):
        pair = span(source)
        overrides.append(pair)
        for name in names_list.split():
            extensions[short_name[name]].append(pair)
    # Outside each explicit Script_Extensions interval, scx defaults to sc.
    gaps = list(complement(overrides))
    for name, aliases in scripts.items():
        for a, b in ranges[name]:
            for c, d in gaps:
                if c > b:
                    break
                if d >= a:
                    extensions[name].append((max(a, c), min(b, d)))
        register("sc=" + name, [(3, a) for a in aliases], ranges[name])
        register("scx=" + name, [(4, a) for a in aliases], extensions[name])

    sequences = defaultdict(int)
    for filename in ["emoji-sequences.txt", "emoji-zwj-sequences.txt"]:
        for source, name, *_ in rows((directory / filename).read_text(encoding="utf-8")):
            mask = 1 << EMOJI.index(name)
            if " " not in source:
                by_name[name].append(span(source))
            else:
                points = tuple(int(c, 16) for c in source.split())
                sequences[points] |= mask
    for name in EMOJI:
        register(name, [(1, name)], by_name[name])
    register("RGI_Emoji", [(1, "RGI_Emoji")],
             [pair for name in EMOJI for pair in by_name[name]])
    assert len(ids) < 1024

    words = defaultdict(int)
    lengths = [set([1]) if by_name[n] else set() for n in EMOJI]
    for points, mask in sequences.items():
        for i in range(6):
            if mask & (1 << i):
                lengths[i].add(len(points))
        # All Unicode 16 emoji sequences are already canonical under the
        # minimum-member representatives used by the insensitive matcher.
        code = 1
        for c in points:
            assert c == representatives.get(c, c)
            code = (code << 21) + c
        words[code] |= mask
    lengths.append(set.union(*lengths))
    return ids, names, bounds, intervals, words, lengths


def packed(name, records, bits):
    width = 4032 // bits
    blocks = []
    for i in range(0, len(records), width):
        values = records[i:i + width]
        assert all(0 <= x < (1 << bits) for x in values)
        blocks.append(hex(sum(n << (j * bits) for j, n in enumerate(values))))
    pages = ["#[\n    " + ",\n    ".join(blocks[i:i + 64]) + "\n  ]"
             for i in range(0, len(blocks), 64)]
    return "def " + name + " : Array (Array Nat) := #[\n  " + ",\n  ".join(pages) + "\n]\n"


def generate(directory):
    for file, digest in PINS.items():
        if sha256((directory / file).read_bytes()).hexdigest() != digest:
            raise ValueError("Unexpected Unicode 16.0 data in " + file)
    with ZipFile(directory / "UCD.zip") as z:
        def ucd(name):
            return rows(z.read(name + ".txt").decode("utf-8"))
        cases, representatives = case_tables(ucd)
        ids, names, bounds, intervals, words, lengths = properties(ucd, directory, representatives)

    license_body = (ROOT / "Leaner/Source/Casing.lean").read_text(encoding="utf-8")
    license_body = license_body.split("/-\nUNICODE LICENSE V3\n")[1].split("\n-/")[0]
    return "\n".join([
        """/-!
Generated by test/javascript/generate-regexp-heap.py. Unicode Character
Database 16.0.0 and Emoji 16.0, © 2024 Unicode, Inc. The pinned sources
and packing algorithm are documented in the generator.
-/
namespace Leaner.Source.Heap.Regex.Unicode.Data
""",
        "def idStart : Nat := " + str(ids["ID_Start"]),
        "def idContinue : Nat := " + str(ids["ID_Continue"]),
        "def emojiBase : Nat := " + str(ids[EMOJI[0]]),
        "def caseCount : Nat := " + str(len(cases)),
        "def stringLengths : Array (List Nat) := #[" +
        ", ".join(str(sorted(s, reverse=True)) for s in lengths) + "]\n",
        packed("cases", cases, 84),
        packed("bounds", bounds, 42),
        packed("intervals", intervals, 42),
        "def nameCount : Nat := " + str(len(names)),
        packed("names", [(key << 10) + value for key, value in sorted(names.items())], 224),
        "def sequenceCount : Nat := " + str(len(words)),
        packed("sequences", [(key << 6) + value for key, value in sorted(words.items())], 224),
        "end Leaner.Source.Heap.Regex.Unicode.Data\n",
        "/-\nUNICODE LICENSE V3\n" + license_body.rstrip() + "\n-/\n",
    ])


if __name__ == "__main__":
    args = ArgumentParser(description=__doc__)
    args.add_argument("directory", type=Path)
    args.add_argument("--check", action="store_true")
    options = args.parse_args()
    text = generate(options.directory)
    if options.check:
        if OUTPUT.read_text(encoding="utf-8") != text:
            raise SystemExit("RegExp Unicode tables differ")
    else:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_text(text, encoding="utf-8")
