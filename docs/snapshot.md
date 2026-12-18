# W05 snapshot wire format 1.0

This is a closed inventory for one logical project root. It carries a
declared build request and exact inputs. Compiler interpretation, executed
module closure and proof evidence are later stages. Never execute inputs.

## Capture and replay

Call `leaner::project::ProjectSnapshot::capture(root, &request, producer)`
with a [SnapshotRequest](../src/project/snapshot.rs). The caller declares
the required files, probes, aliases, graph, config order, runtime paths,
environment and tool identities. W05 does not discover compiler options,
verify the installed tools or parse project configuration. The
[Rust tests](../tests/snapshot.rs) show complete requests.

Supply a stable directory with trusted ancestors. Acquisition rejects a
linked root, symlinks, junctions, hard-linked files and inconsistent case
even in shared directory components. Each input is read once. The host
rechecks identity, size, modification time and lookup results before
returning. This detects ordinary changes and assumes no hostile path swaps.
The union of required paths and probes is limited to 256 paths, 1 MiB of
raw input and 1,048,576 directory entries visited including rechecks.
The encoded document must independently fit the framing limit below.

`encode()` and `ProjectSnapshot::decode(bytes)` operate on complete
documents. On either a captured or a decoded snapshot, `read(path)`
returns recorded bytes for a file or logical alias, `Ok(None)` for an
observed miss and `Err(ViewError::Policy)` for undeclared reads.
The [Node reader](../src/project/decode.mjs) returns a frozen document.
The [Lean reader](../Leaner/Check/Decode.lean) reports one decision per
input when invoked with `lean --run`. Neither opens any paths named in
the document.

Run these checks from the repository root with Lean 4.19.0 on PATH and
`LEANER_REQUIRE_LEAN=1`. The [fixture builder](../tests/w05/fixtures.mjs)
compares all 31 documents without rewriting them.

```sh
cargo test --locked --test snapshot
cargo test --locked --lib project::
node --test test/snapshot.test.mjs test/snapshot-lean.test.mjs
```

## Framing

One document is one UTF-8 JSON object, no final newline. Maximum 1,048,576
bytes, eight nested arrays or objects and 256 items per array. Keys are
sorted in ascending ASCII order. All fields are required exactly once.
Only the fields and string tags below are valid. No escapes, whitespace
outside strings, JSON numeric tokens, implicit defaults or trailing bytes
are allowed. Every wire string uses ASCII. Arbitrary JS text is a string of
lowercase four-digit hex UTF-16 code units in order, including unpaired
surrogates. All digests are SHA-256, 64 lowercase hex digits.

| Envelope key | Value |
| --- | --- |
| `dependencies` | Tool digests in order, adapter, compiler, host, then libraries in array order. Preserve repeats. |
| `digest` | Hash of the exact canonical payload bytes. |
| `family` | `ProjectSnapshot` |
| `length` | Canonical unsigned decimal string counting payload bytes, no leading zero. |
| `major`, `minor` | Strings `1` and `0`. |
| `payload` | The object below. |
| `producer` | Digest identifying the producer build. |
| `request` | Hash of the ASCII concatenation `ProjectSnapshot/1.0`, LF, producer hex, LF, digest hex. No final LF. |

## Payload

A path is the file ID under the logical root. Use 1–240 ASCII bytes and
slash-separated nonempty segments matching `[A-Za-z0-9._-]+`. Reject a
trailing dot, dot segments and Windows device names CON, PRN, AUX, NUL,
COM1–9 and LPT1–9 before the first dot, ignoring ASCII case. Sorted lists
are strictly increasing by the stated key, with no duplicates.

| Key | Value |
| --- | --- |
| `aliases` | Sorted by path. Each `{path,target}` maps a logical path to another alias or file path. Every chain must terminate at a file. |
| `case` | `sensitive`. Reject ASCII case collisions even on a sensitive host. |
| `configs` | Unique ordered config file paths, bases first. Empty for an explicit file list. |
| `edges` | Ordered `{from,specifier,to}` records. Both endpoints are file paths of kind module. Specifier is nonempty JS text. Module cycles are legal. |
| `entry` | One of the roots. |
| `environment` | Sorted by name. Each `{name,value}` contains a name matching `[A-Z_][A-Z0-9_]*` and JS text. No ambient environment. |
| `files` | Sorted by path. Each `{bytes,digest,encoding,kind,path}` has lowercase two-digit hex per original byte, raw byte digest, `utf8-bom` exactly when starting with EF BB BF, otherwise `utf8`. Require valid UTF-8 and at most 65,536 bytes. Kinds are `module`, `config`, `lock`, `package`, `declaration`. |
| `probes` | Sorted by path. Each `{path,state}` is `present` for a file, `missing` for an explicitly observed absence. Never probe an alias. |
| `profile` | `ts5.9.3-strict-es2022-esnext-bundler` fixes the candidate options, ECMA-262 2025, import condition and no transforms. |
| `roots` | Nonempty ordered unique file paths of kind module. |
| `runtime` | Sorted by path. Each `{path,value}` maps a file or alias to observable runtime JS text, including an explicitly empty string. Omit unobservable paths. |
| `symlinks` | `reject`. Logical aliases are declared explicitly. |
| `tools` | `{adapter,compiler,host,libraries}` contains three digests and a nonempty list of `{digest,path}` sorted by library path. |

The configs list covers exactly the config files. File IDs, alias IDs and
missing paths form one namespace. After ASCII case folding, no ID can
equal another ID or be a proper directory prefix of it. Libraries
occupy their own namespace with the same rules. The dependency array
leaves room for 253 libraries. All JS text fields allow at most 4,096 units
and environment names at most 128 bytes. Order matters for roots, edges
and config chains. File kinds distinguish lock and metadata dependencies.
There is no machine checkout prefix in an ID. Digests identify bytes and
do not confer trust on a caller-supplied toolchain.
