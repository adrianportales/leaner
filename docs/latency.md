# Quota translation latency

This local [QA-05](../specs/08-qualification.md#qa-05--resource-and-scale-qualification)
measurement covers installed CLI startup, reading [Quota](../examples/Quota.ts),
running a fresh Node and TypeScript checker, translation and publication
of a new Lean file. Installation, version checks, output validation and
Lean verification are outside the timer. The OS file cache can stay warm.

## Repeat the measurement

Use the [baseline prerequisites](baseline.md#run) with the locked TypeScript
package installed and locked crates cached. Lean is optional here. Start
from a clean checkout and leave tracked files unchanged throughout.

```sh
node test/baseline/latency.mjs
```

The [runner](../test/baseline/latency.mjs) installs a fresh release binary
offline in a temporary directory. It sets `LEANER_TYPESCRIPT` explicitly to
the checked package and limits PATH to the running Node directory. From an
unrelated working directory, each of 30 sequential invocations runs
`leaner --namespace Quota <input> -o <output>` with absolute paths and a
distinct output file. The 60-second limit applies to each invocation.

A sample requires exit 0, empty stdout and stderr, and a new regular file
matching the [reviewed output digest](../test/proofs/sources.json).
The runner prints the report path under `target/latency/` and updates the
JSON after each verified sample. Preserve failed and interrupted reports.
Rerun from scratch after resolving the cause. Only successful runs report
percentiles.

Read `samplesMs` in invocation order. The median averages the middle pair.
The nearest-rank p95 is the 29th fastest of 30 measurements. The slowest
sample is included. Record the checkout revision, hardware, executable
digests and final report hash before comparing runs on the same workload.

## Windows measurement on 2026-12-16

At `9f712d13f97733372308097f232730c91838e48d`, all 30 invocations produced
the pinned 963-byte output from the 515-byte source. The median was 1.957 s,
the p95 was 2.076 s and the slowest run took 2.164 s.

The shared Windows x64 host (10.0.26300) had an Intel Core i9-12900HK with
20 logical processors and 31.7 GiB usable RAM. The run used Node 24.21.0,
TypeScript 5.9.3, Cargo and rustc 1.99.1, and Leaner 0.1.0.

| Artifact | SHA-256 |
| --- | --- |
| Installed CLI, 1,382,912 bytes | `a73cf02de54206ab70cfccac6d66338e4d31135e0a2176672a20f65d414518dc` |
| QuotaLatencyReport | `7a93aa42be208f6fe58f6c085596b4df5a59f05047301163fbf4edcf4b428b0f` |

Background load and disk cache state were uncontrolled. This is a local
calibration for one fixture. Release qualification and translation correctness
remain separate checks.
