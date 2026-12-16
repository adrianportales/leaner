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

Compare the hashes and section counts above. Investigate differences before
updating the measurements. Run in a new container for each repetition.
