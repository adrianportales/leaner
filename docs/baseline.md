# Reproduce and inspect the M0 baseline

This is a compatibility check on the existing compiler. A successful report
establishes that the selected regression checks and generated-definition proofs
passed for the recorded inputs. The [first claim](../tests/claims/claim.json)
still lacks a proof that emitted JavaScript and Lean agree.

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
checked copy to both Rust and Node. The build may populate Cargo's shared cache.
No pre-existing Cargo targets or Lake outputs are copied. Keep the checkout
unchanged during capture.

CI runs two Ubuntu jobs and compares their reports. A local pair can exercise
directory independence on one machine. It shares hardware, tools and caches.
The comparison checks revision, input bytes, toolchain, test identities, CLI
observations, generated examples and proof reports. It rejects a repeated run
ID, dirty tracked inputs, unsuccessful reports and missing evidence. Distinct
IDs alone cannot establish worker independence. The comparison reports binary
equality separately because the default TypeScript lookup embeds the build
directory and executable metadata can vary. Treat reports as trusted build
records. The comparison provides no authentication or deployment attestation.

## Read a report

The runner saves `BaselineReport` after each lane. A failed command exits
nonzero. Inspect `lanes`, `error`, `commands`, `nodeFailures` and `proof.errors`.
Later checks stay skipped. Repeat a failed or interrupted run from scratch.
Keep the original report and digest for comparison. Time limits indicate an
incomplete check and say nothing about program termination.

| Evidence | Execution and limits |
| --- | --- |
| Inputs and tools | Per-file SHA-256, revision, platform, locale, tool versions and executable digests. Timing is wall time per command. Peak KiB is maximum RSS for each Node test process, excluding its children. Combined process peak and release latency percentiles remain open. |
| Rust | Cargo tests the library and debug CLI. [Installation parity](../tests/installation.rs) compares the library to the installed release under aligned options, including Unicode paths and JSON diagnostic positions. Ordinary `cargo test` relocates the debug CLI unless an installed path is supplied. |
| Node | The debug CLI runs the [compatibility fixtures](../test/support.mjs). Each trace records arguments, stdin and stdout digests, exit status and diagnostic codes with one-based UTF-16 positions. File-backed cases also have assertions in their test sources. Test inputs and reviewed expectations are distinct from observed runs. |
| Examples | The installed release runs from an unrelated directory with explicit checker and Lean paths. `--verify --check` verifies Quota, Numbers and VS Code and compares exact bytes with checked-in files. The verifier embeds Binary64, Arithmetic, Bitwise and Number. |
| Proofs | Lake builds the consuming projects. The [proof audit](../test/proofs/README.md) rebuilds in isolation, compares compiled modules and checks each requested proposition and axiom closure. |
| External cases | `node test/corpus/inventory.mjs` prints pinned identities and missing variants. [Worker controls](../test/corpus/README.md) use trusted synthetic probes. The external runs are still blocked. |

In ordinary `npm test` without Lean, the runtime build and Lean-dependent checks
in claims, CLI verification, differential, enum, number-bitwise, number-compiler,
number-differential, proof-audit, proofs, quota and vscode can be skipped.
The strict baseline sets `LEANER_REQUIRE_LEAN=1` and rejects any skip, empty
selection, ignored test or missing required fixture suite.

## Review changes

The [frozen observations](../test/baseline/expected.json) cover each suite's
ordered CLI calls. The help banner ignores the Windows executable suffix.
The Unix hard-link refusal has a separate expectation. Temporary output paths
are represented by their basenames under `<scratch>`. The runtime and Lake
source locks live in [sources.json](../test/proofs/sources.json).

Investigate each changed byte or diagnostic against its fixture and the
[compatibility register](../specs/coverage/README.md). Review intended changes
and their effects on proof requests before updating a pin. A failing
comparison supplies evidence of a discrepancy, never an automatic replacement
expectation. See the [checkpoint](superpowers/plans/2026-12-16-m0.md) for
the tested revision, environment and outstanding work.
