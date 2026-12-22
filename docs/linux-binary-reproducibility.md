# Linux CLI reproducibility

Four clean builds isolated the effect of absolute paths on the M0 Linux
baseline. Changing only the Cargo target directory left both executables
byte-identical. Moving the source changed a path the executable uses to
locate TypeScript. The [Windows study](binary-reproducibility.md) found
a similar lookup path and additional linker variation.

## Controlled builds

On 2026-12-16 the test used compiler sources from
`262275b6429dfe60be17e2858715ab45983a4f18` and Ubuntu 24.04 x86-64 image
`sha256:f36041bd8eef93e2b7d60ba82dacf7fd67bc1c3c4a4fbefd15b2c1c75a5059c9`.
The toolchain was Rust and Cargo 1.100.1, Node 22.24.0, TypeScript 5.9.3
and Lean 4.19.0. Each trial used default Rust flags, `cargo build` and
`cargo install --path .`, both locked and offline with fresh output and
installation directories. All builds shared the toolchain and registry cache.

The first letter selects the source (`src-a` or `src-b`), the second the
Cargo target (`obj-a` or `obj-b`). The repeated `aa2` trial used the same
paths as `aa`. Both executables from `aa2` and `ab` matched `aa` byte for byte.

| Trials | Profile | Bytes | Raw executable SHA-256 |
| --- | --- | ---: | --- |
| aa, aa2, ab | Debug | 23,320,176 | `07b24724dd489d6b47d2befb3956f0b75d69a9965323a26bf2c121c32447296c` |
| ba | Debug | 23,320,176 | `f5c2af681146a10cb17a90fe758d01696379420a67541ef545b8c81a6e14225c` |
| aa, aa2, ab | Installed release | 1,839,952 | `d91169699ab487c8d435c6c233380d78ab91d3233cbf626fa12f7e02d6c27fee` |
| ba | Installed release | 1,839,952 | `86472bcee57512e2ef9ed5533e864761a43914605ed70acbea9d3d352f13d10c` |

## Source relocation

Comparing `aa` with `ba` changed 21 release bytes and 250,156 debug bytes.
Offsets are zero-based. The section tables and machine code matched.

| ELF section | Debug bytes changed | Release bytes changed |
| --- | ---: | ---: |
| `.note.gnu.build-id` | 20 | 20 |
| `.rodata` | 1 at `0x4fc11` | 1 at `0x2232f` |
| `.debug_info` | 14,218 | Absent |
| `.debug_str` | 235,917 | Absent |

The `.rodata` byte changed from `a` to `b` at the end of the source directory.
[Checker lookup](../src/check.rs) uses `CARGO_MANIFEST_DIR` when
`LEANER_TYPESCRIPT` is absent. From outside both sources, each executable
reported `CLI_TYPESCRIPT` (exit 2) with its own missing package path. With
the explicit checker, all eight passed `--verify --check` against the pinned
Quota example.

In the debug build, `DW_AT_comp_dir` moved from string offset `0x1def84`
to `0x1a2bad`. To isolate the effect, the script replaces the two source
directories with one marker in private copies. The sorted NUL-delimited
debug strings then match. The decoded `readelf` records also match after
removing indirect string offsets. These comparisons explain the debug
differences and leave the raw digests above intact.

These checks cover one image and equal-length paths. Keep comparing the
raw binary hashes separately from fixture observations. No compiler flags
or fallback behavior changed. The experiment makes no claim about general
reproducibility or translation correctness.

## Compare current project outputs

The current build also reads `lean-toolchain` when embedding the runtime
and constructing a project manifest. The experiment copies the pin into
each source tree. The number of source paths in read-only data depends on
the compiler and the sources. For each occurrence of the full source path
in `.rodata`, the comparison requires precisely the final `a` to change to
`b`. Any other change there or to machine code fails.

Relocated release builds can differ in symbol order and in the decimal
suffixes of names ending in `.llvm.<digits>`. The script compares
sorted symbol records after removing the table index and replacing only
that suffix. Addresses, sizes, types, bindings, visibility and section
references must still match. It also compares the sorted string table
entries with that same suffix substitution. It then uses `objcopy` to
compare release images without static symbols in separate files. All
raw hashes, CLI tests and publications use the untouched executables.

The [project comparison](../test/baseline/linux/project.mjs) runs after
the ELF checks. It selects the same locked TypeScript and Acorn packages
explicitly for every executable and exercises the
[two-file project](../examples/project/project.json) on the JavaScript
and heap targets. It checks each distinct producer's canonical publication
against the [independent replay](../test/project/manifest.mjs), including
the stock compiler writes, the load graph and the generated Lean imports.
For a given target the generated code must match across all builds.

For each profile the repeated build and changed target directory must
recognize the original generation as fresh. Moving the source changes
the raw executable identity. The relocated build must recognize its own
publication, and both builds must reject the other's digest with
`CLI_STALE`. The test rereads every generation to ensure the checks
preserved the published bytes. The CLI uses the raw executable hash
throughout. Section comparisons are only a diagnostic aid.

## AArch64 observations on 2026-12-22

Repeated the four builds locally on Linux AArch64 with sources from
`ffb7662`, Rust 1.90.0, GNU binutils 2.44, Node 22.16.0, TypeScript 5.9.3
and Lean 4.19.0. The same-source trials `aa`, `aa2` and `ab` matched byte
for byte in both profiles. The two source paths were equal in length.

| Trial | Profile | Bytes | Raw executable SHA-256 |
| --- | --- | ---: | --- |
| aa, aa2, ab | Debug | 41,422,096 | `4dac96432fb6eebe069b183297e09bdd75ec6b205155113794b94f45eabeb389` |
| ba | Debug | 41,422,096 | `dcd93114c18e6f7337589e3d85b4d538ca80f6e77b5f55e5a5ee79c6ae24c556` |
| aa, aa2, ab | Installed release | 6,018,064 | `f57b75b5945c15c4cdd9c70a2d6cd5d7ef8f91e792c224f3cd19e855e127e636` |
| ba | Installed release | 6,018,280 | `ba3e8e4adf46ce979270eaa6036c2ffbfa8c5e8d8d3436e10ceb871673f30726` |

Relocation left `.text` identical in each profile. In read-only data
seven path bytes changed in debug and five in release. Both build IDs
changed. The other changed sections were `.debug_info` and `.debug_str`
in debug and `.symtab` and `.strtab` in release. The release string table
grew from 449,995 to 450,218 bytes, shifting later file offsets. The
decoded debug comparison, symbol records and string comparisons above
all matched. These are separate measurements from the x86-64 image.

To repeat the local experiment on a trusted Linux host, use a checkout
with the locked Rust and npm dependencies already cached, the matching
Lean toolchain in `PATH`, and GNU binutils. Run the worker in a disposable
copy. It installs dependencies offline, creates `trial/` and leaves the
eight binaries, publications and inspection files there.

```sh
mkdir -p target
work=$(mktemp -d target/relocation.XXXXXX)
git archive HEAD | tar -xf - -C "$work"
(cd "$work" && sh test/baseline/linux/elf.sh)
```

## Replay

Use a trusted local Linux x86-64 Docker engine with the [M0 image](baseline.md).
Set `image` to the local digest recorded in `image.id`. From a shell that
preserves binary pipelines, run the [experiment](../test/baseline/linux/elf.sh)
on a committed checkout. The worker receives only tracked files.

```sh
git archive HEAD | docker run --rm --pull=never --init --network=none \
  --cap-drop=ALL --security-opt=no-new-privileges --pids-limit=1024 \
  --cpus=4 --memory=6g -i "$image" timeout -k 10s 25m sh -ec \
  'mkdir checkout; cd checkout; tar xf -; sh test/baseline/linux/elf.sh'
```

Run in a new container for each repetition. For the historical
measurements use the recorded sources and toolchain. For a current build,
record its revision, hashes and section counts separately. Investigate any
change outside the recorded paths, build IDs, debug information and
symbol differences described above.
