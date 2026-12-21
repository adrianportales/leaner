# Reproduce and inspect the M0 baseline

A successful report records the selected regression checks, generated-definition
proofs and [JavaScript certificate replay](javascript.md) for the captured inputs.
The [first TypeScript claim](../tests/claims/claim.json) remains distinct from
the checked JavaScript examples. The report supplies no general preservation
or engine-conformance guarantee.

## Run

Use a clean checkout with Git, stable Rust, Node ≥22.13, npm and the [pinned
Lean toolchain](../lean-toolchain). On Windows use a Visual Studio x64 developer
shell with both MSVC and the Windows SDK, as described in the [README](../README.md).

```sh
npm ci --ignore-scripts
npm run baseline
```

The command prints its report path at startup and a SHA-256 digest at completion.
Run it in a second checkout or on another worker with matching tools and platform.
Pass the two printed JSON paths to the comparison command.

```sh
npm run baseline:compare -- first.json second.json
```

Each invocation copies Git-tracked working files into an empty directory with a
non-ASCII name. It checks the TypeScript package entry, compiler and five adapter
libraries before copying the installation. Set `LEANER_TYPESCRIPT` to an absolute
package directory to test a specific installation. The worker supplies that
checked copy to both Rust and Node. It also checks Acorn 8.15.0's package
metadata and parser before and after copying the package. Set `LEANER_ACORN`
to an absolute package directory to select that installation.
The build may populate Cargo's shared cache.
No pre-existing Cargo targets or Lake outputs are copied. Keep the checkout
unchanged during capture.

The [CI workflow](../.github/workflows/verify.yml) defines two Ubuntu jobs
and a comparison job. A local pair can exercise directory independence on
one machine. It shares hardware, tools and caches.
The comparison checks revision, input bytes, toolchain, test identities, CLI
observations, generated examples and proof reports. It rejects a repeated run
ID, dirty tracked inputs, unsuccessful reports and missing evidence. Distinct
IDs alone cannot establish worker independence. The comparison reports binary
equality separately because the default TypeScript lookup embeds the build
directory and executable metadata can vary. See the [Windows](binary-reproducibility.md)
and [Linux](linux-binary-reproducibility.md) experiments. Treat reports as trusted build
records. The comparison provides no authentication or deployment attestation.

## Replay in two local Ubuntu workers

Use Git, Node ≥22.13, npm and a trusted local Docker engine with BuildKit
and Linux x86-64 containers. Start from a clean tracked checkout. The workers
receive a Git bundle containing `HEAD` and its history. Untracked files stay
on the host. Use only trusted repository code.

```sh
npm run baseline:linux
```

For an offline repeat with a trusted, previously built local image, use
`npm run baseline:linux -- --image-id path/to/image.id`. This skips the
build, disables pulls and copies the image digest into the new run directory.
Use an image with the required tools and cached dependencies. If they have
changed, build a fresh image and review the difference.

The [image build](../test/baseline/linux/Dockerfile) uses the network for
tools and locked dependencies. The base images and Lean archive have digest
pins. Ubuntu packages can change between builds. Docker retains the image
and build cache. Each worker clones into its own writable layer, installs
offline with npm scripts disabled and runs the strict baseline. The two
workers share the same image, kernel and host. Each has no network or host
mounts, a 25-minute timeout and limits of 4 CPUs, 6 GiB and 1,024 tasks.
This checks clean builds and leaves hosted CI and hostile input isolation
as separate checks.

The command prints a new directory under `target/baseline-linux/`. Follow
`first.log` and `second.log` there. Keep the image ID, container IDs, logs and
reports together. A successful comparison writes `comparison.json` with the
two report hashes and the shared evidence digest. To recheck it, pass the
paths to `first.json` and `second.json` to `npm run baseline:compare --`.

If interrupted, inspect the logs and any `.json.partial` files. A missing
comparison leaves the pair unverified. Check the recorded `.cid` values
against `docker ps` for surviving workers. Keep any leftover `source.bundle`
private. Preserve the original diagnostics and start a fresh pair after
addressing the cause.

## Check isolation with synthetic inputs

After `npm ci --ignore-scripts` and the Linux replay, pass the path to the
local replay image ID. Use a trusted local Docker engine with cgroup v2 and
the repository's toolchain image. No image is pulled by this command.

```sh
npm run baseline:isolation -- path/to/image.id
```

Three disposable containers separately parse a synthetic TypeScript package,
run a fixed async JavaScript control and check a small Lean example.
Only the role's own temporary input directory is mounted read-only. The
driver compares input digests before, inside and after each run. The worker
checks its UID, effective capabilities, privilege restrictions, loopback-only
network, read-only filesystems and cgroup limits. Each gets a 64 MiB private
scratch directory, 1 CPU, 512 MiB RAM, no swap, 64 tasks and a 20-second
command limit. The driver records progress in `target/isolation/`. Check the
worker statuses and stderr on failure. A missing image blocks the first
worker and leaves subsequent checks skipped. A missing or malformed ID file
stops the run before any worker starts. Its report records the error.

This exercises trusted probes on a shared kernel. The containers can read
the shared toolchain image. The driver accepts no external submissions.
Corpus execution, adversarial isolation review and production qualification
remain separate work.

## Read a report

The runner saves `BaselineReport` after each lane. A failed command exits
nonzero. Inspect `lanes`, `error`, `commands`, `nodeFailures` and `proof.errors`.
Later checks stay skipped. Repeat a failed or interrupted run from scratch.
Keep the original report and digest for comparison. Time limits indicate an
incomplete check and say nothing about program termination.

| Evidence | Execution and limits |
| --- | --- |
| Inputs and tools | Per-file SHA-256, revision, platform, locale, tool versions and executable digests. Timing is wall time per command. Run `npm run baseline:latency` separately for [30 fresh Quota translations](latency.md) with the installed release. |
| Memory | `peakKiB` records maximum resident memory for each Node test process, excluding children. On Linux, `processTreeMemory` samples the runner, sampler and descendants via procfs every 100 ms. Incomplete scans are discarded and counted. `partial` indicates omissions and `unavailable` means no estimate. Scans can miss short peaks and count shared pages repeatedly. |
| Rust | Cargo tests the library and debug CLI. [Installation parity](../tests/installation.rs) compares the library to the installed release under aligned options, including Unicode paths and JSON diagnostic positions. Ordinary `cargo test` relocates the debug CLI unless an installed path is supplied. |
| Node | The debug CLI runs the [compatibility fixtures](../test/support.mjs). Each trace records arguments, stdin and stdout digests, exit status and diagnostic codes with one-based UTF-16 positions. File-backed cases also have assertions in their test sources. Test inputs and reviewed expectations are distinct from observed runs. |
| Examples | The installed release runs from an unrelated directory with explicit checker and Lean paths. `--verify --check` verifies Quota, Numbers and VS Code and compares exact bytes with checked-in files. The verifier embeds Binary64, Arithmetic, Bitwise and Number. |
| JavaScript | The installed CLI runs `--certify --check` on Same in an unrelated directory. Lake builds JavaScriptProofs. The runner checks the [audit](../test/javascript-audit.lean), the [fixed comparison inventory](../test/baseline/javascript.json) and command output digests. The comparison across runs also includes generated Lean bytes by digest. |
| Proofs | Lake builds the consuming projects. The [proof audit](../test/proofs/README.md) rebuilds in isolation, compares compiled modules and checks each requested proposition and axiom closure. The runner and comparator check each report against the expected roots, assumptions count, trust policy and audit output digest. |
| External cases | `node test/corpus/inventory.mjs` lists missing variants. With a [separate cache](../test/corpus/README.md), `node test/corpus/verify-cache.mjs target/corpus-cache` checks the 24 pinned files without executing them. The 15 upstream variants remain blocked. |

In ordinary `npm test` without Lean, the runtime build and Lean-dependent checks
in claims, CLI verification, differential, enum, javascript, number-bitwise, number-compiler,
number-differential, proof-audit, proofs, quota, snapshot-lean and vscode can be skipped.
The strict baseline sets `LEANER_REQUIRE_LEAN=1` and rejects any skip, empty
selection, ignored test or missing required fixture suite.

## Review changes

The [frozen observations](../test/baseline/expected.json) cover each suite's
ordered CLI calls. The help banner ignores the Windows executable suffix.
The Unix hard-link refusal has a separate expectation. Temporary output paths
are represented by their basenames under `<scratch>`. The runtime and Lake
source locks live in [sources.json](../test/proofs/sources.json).

Investigate each changed byte or diagnostic against its fixture and the
[compatibility register and severity policy](../specs/coverage/README.md). Review intended changes
and their effects on proof requests before updating a pin. A failing
comparison supplies evidence of a discrepancy, never an automatic replacement
expectation. See the [checkpoint](superpowers/plans/2026-12-16-m0.md) for
the tested revision, environment and outstanding work.
