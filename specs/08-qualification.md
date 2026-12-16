# 08 · Production qualification and operations

**Release policy proposal.** Apply these gates to one versioned profile and its advertised assurance level. All numeric targets below are starting engineering budgets to calibrate against actual workloads in M0. No measurements were made for this plan. Freeze budgets and corpus membership before running a release candidate. Changes require recorded rationale, reviewer and a rerun. Correctness and evidence-integrity requirements have no performance waiver.

## QA-01 · Build a reproducible evidence matrix

Use one key per source snapshot, effective build, JS artifact, semantics and runtime revision, compiler binary, Lean toolchain, host, environment, test or theorem, input and schedule. Record custody and digests, observed status, supported claim, first differing event, references to private raw output and a replay recipe. Keep expected results reviewed separately from implementation changes. The [external inventory and accounting rules](07-external-suites.md) apply to all test lanes.

| Lane | Comparator and acceptance | Distinct fault detected |
|---|---|---|
| Front end | Matching reference compiler on a sealed project, full diagnostics, file set, resolution and exact executable bytes | Wrong binding, library, helper or option |
| Semantics | Independently derived tiny examples, clause rules, side-condition proofs and specification-based execution | Common defect shared by translator and Lean runner |
| Direct runtime | Tagged inputs to the actual Lean primitive with known independent answers | Incorrect rounding, coercion, state update or completion rule |
| End to end | Real emitted JS versus actual generated Lean under the same world and protocol | Miscompilation between otherwise correct components |
| Representation | Reference relation, executable interpreter, compiled Lean runner, optimized and pure views where eligible | Printer, execution engine, optimization or certificate mismatch |
| Proof | Exact statement, root set, kernel acceptance, premise and axiom closure, independent replay | Checked wrong statement, illicit assumption, stale proof |
| Deployment | Installed package and real entry points on each advertised platform with release metadata | Debug-only success, wrong loaded file, missing library or untested distribution |

Do not claim independent evidence for two paths sharing an oracle. For example, arithmetic answers produced by the same printer as both expected and actual can conceal a literal conversion defect.

## QA-02 · Specify the differential experiment

1. **Freeze.** Capture the exact TS program, build choices, emitted JS, entry call sequence, inputs, dependency store, scheduler policy, timezone, locale, Unicode and ICU data, seed, host builds and budgets. Verify the hash of the entry actually executed.
2. **Control.** Execute a reviewed fixture in isolated reference environments. Use Node for its host profile, Bun for its own profile, and both for portable cases. For unresolved language differences, consult the pinned edition and a sufficiently independent implementation or mechanized reference. A majority cannot override the applicable rule.
3. **Translate.** Compile from the same snapshot without executing source. Record which profile accepted it, verify freshness and resolve every required operation. Execute the generated Lean module, with selected small witnesses checked by kernel reduction. Separately drive the primitive and reference relation for localization.
4. **Observe.** Capture the value, completion, pre/post reachable graph, selected callback interactions, mutations, I/O and event order. For deterministic executions compare exactly up to the declared relation. For open behavior verify membership in the permitted trace set or compare under synchronized choices that both hosts allow. One observed schedule cannot establish exhaustiveness.
5. **Localize.** Compare source capture, executable bytes, logical operations and finally outputs. Attribute a discrepancy to fixture, harness, host, grammar, runtime, lowering, emission, proof policy or model. Minimize while keeping the relevant semantics, pin the reduction, preserve the original counterexample and rerun every affected claim after a fix.

### Observation format

| Value | Representation and matching policy |
|---|---|
| Numeric | Fixed-width binary64 words for finite numbers, both zeros and infinities. Tag language NaN with the applicable equality rule. Preserve bytes when visible. Arbitrary signed bigints remain exact. |
| Other primitives | Distinct tags including undefined, null, booleans, UTF-16 units and symbol identity or registry key. Keep absent fields and array holes distinct. |
| Graph | Roots and identity table with edges, cycles, ordered keys, descriptors, prototypes, buffer ranges and detachment. Reuse one renaming over inputs, outputs, exceptions and events. Preserve aliasing back into the input. |
| Completion | Parse, early, resolution, runtime and host phase. Include arbitrary thrown value, relevant constructor/realm and observable error fields. Model-dependent wording is excluded only when outside observations. |
| Effects | Logical event IDs, cause and order, input/output graph references, visible writes, callbacks, suspension/resume and terminal or pending disposition. Record observer capabilities and loss of fidelity. |

Avoid JSON serialization of JS values as the oracle. Never call user stringification, accessors, iterators or proxy traps to take an allegedly passive snapshot. JS reflection itself can invoke traps. Use explicit observations in the source harness, verified construction logs or reviewed engine instrumentation. Unavailable internals limit the claim. Validate the observer with self-tests covering graph aliasing, an accessor that counts reads, sentinel exceptions and invisible mutations.

## QA-03 · Combine directed, generated and adversarial cases

- Maintain a permanent small positive, negative, interaction and boundary set per rule. Each regression has a minimal witness, an upstream or internal origin, an independently derived expected outcome, and a control that fails if that comparison is disabled.
- Generate well-scoped TS/JS programs, inputs and project graphs biased toward reachable edges and meaningful combinations. Separately generate malformed artifacts and negative programs. Track generated, checker-accepted, admitted, executed, distinct-rule and inconclusive counts. A generator producing mostly rejections earns little runtime coverage.
- Use [fast-check](https://github.com/dubzzz/fast-check) as a candidate for seeded input generation and shrinking. Shrink the program, world and trace together, preserving the failing phase, applicable profile and divergence class. Retain seeds, shrunk examples, generator version and exact bytes.
- Use only justified metamorphic relations. For example, renaming a fresh private local requires absence of reflective observations, capture and direct eval. Rechunking a byte stream is admissible only for a chunk-independent specification. Reordering floating-point sums is a deliberate **negative** control.
- Build bounded state exploration for small heaps, schedulers and shared-memory scenarios. Publish depth, agent, job, choice and size limits. Compare allowed outcomes, prohibited outcomes and coverage of enumerated states. Require proof for any reduction that claims to preserve exhaustive coverage.
- Mutate the compiler or model in a controlled test build. Seed wrong zero sign, rounded literal, duplicated getter, missing receiver, lost assignment before throw, swapped iterator cleanup precedence, reordered job, alias split, altered helper, missing theorem, weakened precondition and stale package. Every sentinel must be caught by its assigned gate. Analyze surviving automated mutations for equivalence or missing tests.

**Initial campaign targets.** For a newly enabled feature require one independent directed case per semantic rule branch, one invalid/downgrade case where applicable and at least one cross-feature interaction. Run 1,000 distinct admitted generated examples per changed family nightly and 10,000 per enabled family for release, or enumerate a documented smaller finite domain. Batch executions and measure distinct paths. Generate additional malformed inputs separately. These budgets detect regressions and make no statistical guarantee of correctness.

## QA-04 · Require evidence from real applications

Keep a fixed development corpus and a separately reviewed holdout. Start with the three [local examples](../examples/), then capture unedited files, dependency closures and tests from actively used packages with reviewable rights. [Node's CITGM](https://github.com/nodejs/citgm) illustrates ecosystem-level regression testing. Use it for candidate selection and comparison methodology. A package's own passing tests do not establish translation coverage.

| Stage | Minimum proposed cohort | Required result |
|---|---|---|
| Pure candidate | Existing examples and three independent real modules from distinct projects | No source rewriting to gain acceptance. Each has a useful proved claim, independently reviewed boundary, failing mutation and reproducible call comparison. |
| Core candidate | At least five packages spanning data conversion, state, callbacks, errors and cyclic modules, including two held out during development | Report whole-project and reachable-entry coverage, required fixtures, all dependencies, residual assumptions, blocked paths and clean-install evidence. |
| Host candidate | Two real consuming services per named host, one with failure and cancellation paths, plus a version transition | Shadow validation on approved, non-sensitive fixtures, reviewed operational contracts, load/exit behavior and rollback rehearsal. No production traffic mutation. |

Pre-register projects, entries and intended claims. Report rejected candidates even when the successful cohort must grow. Measure total projects, closed dependency graphs, reachable operations, exports, requested and discharged properties separately. A successful extracted pure helper is never a successful application translation.

## QA-05 · Resource and scale qualification

Use locked benchmark snapshots, recorded host image and hardware, initially a dedicated 8-core worker with 32 GiB RAM and local SSD. Report median, p95, worst time, peak combined process memory, artifact size, kernel checking time, proof search time, dependency invalidation and cache hit rate. Use at least 30 measured runs for release latency percentiles. Separate cold installs, clean builds, warm builds and one-edit updates. Also record branch growth, proof term size, environment size and explanation latency.

| Workload | Provisional candidate budget |
|---|---|
| Small single-file fixture, ≤1,000 source lines | Cold translation p95 ≤5 s. Report Lean elaboration separately. |
| Closed project, 100 files and approximately 25,000 source lines | Cold capture plus translation p95 ≤90 s, peak combined memory ≤8 GiB. One local body edit without interface change p95 ≤15 s for translation. |
| Application verification | Complete reviewed pilot proof set from a clean checkout ≤30 min and ≤16 GiB on the reference worker. Measure every proof family and cache reuse separately. |
| Scale characterization | 1,000 files and approximately 250,000 lines, large dependency cycles, 1,000 sequential branches, long literal and deeply nested inputs. No crash, uncontrolled growth or partial publication. Publish time to rejection where outside limits. |
| Cache and failure durability | 1,000 mixed edits, interrupts and restarts. Zero stale successes, mismatched clean results, orphan processes or corrupted published bundles. |

A slow proof returns an explicit incomplete result. Split expensive theorems or improve proof reuse. Never replace a proof with native execution to meet latency. For release, investigate a repeatable regression above 15% in p95 or peak memory against the same previous workload. Approve a new measured budget only with an impact statement and capacity plan.

## QA-06 · Isolate translation, proof checking and test execution

Treat package metadata, files, proof submissions, generated evidence and third-party tests as untrusted inputs. Use a restricted analysis worker with a read-only snapshot and allowlisted compiler dependencies. No source execution, automatic installs, project hooks, network or credential inheritance. Bound file counts, depth, decoded data, child lifetimes, total CPU and memory, output and temporary storage. Record the effective tools and reject unexpected path changes. Cover missing dependencies, read-denied versus file absent, cancellation, full disk, malformed data, conflicting writers and output aliases.

Use separate disposable OS-isolated workers for JS execution and untrusted Lean builds, with no production secrets, shared writable caches or signing authority. Disable the network by default. Admit only reviewed fixtures and explicit local test services. Pin trusted imports and challenge files outside the submission. Node documents that [the VM API](https://nodejs.org/api/vm.html) and [process permissions](https://nodejs.org/api/permissions.html) do not isolate malicious code. Review [Lean proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) before accepting externally supplied proofs. Independently recheck evidence before signing.

Record minimal diagnostic metadata by default. Keep source, inputs, proof artifacts and traces in access-controlled storage with declared retention, deletion and opt-in sharing. Redact paths and sensitive values in ordinary logs. Confirm redaction, isolation, cleanup and least-privilege behavior with non-sensitive canary data and failure drills.

## QA-07 · CI, packaging and provenance

| Trigger | Mandatory work |
|---|---|
| Every change | Current Rust formatting and lint checks, locked Rust tests, Node regression fixtures with Lean required, fresh generation, real consuming Lake builds, theorem inventory and axiom audit, changed clause cases, negative proof controls and selected external shards |
| Nightly | Full affected suite inventory, cross-engine differentials, generated and stateful campaigns, failure injection, incremental versus clean comparison and trend report |
| Weekly and before promotion | Full candidate matrix from clean workers, complete applicable external variants, holdouts, scale tests, mutation sentinels, proof replay, package installation and upgrade drills |
| Dependency or semantic change | Diff inventories and affected claims, run previous and candidate combinations, independently review changed expectations and issue migration notes |

Start with Linux x86-64, Windows x86-64 and macOS arm64 candidates. Release only the cells that pass, clearly listing the rest. Pin supported patched releases per the [Node release schedule](https://nodejs.org/en/about/previous-releases), compiler binary, Rust toolchain, Lean/Lake, OS image and relevant host libraries. Historical test pins remain fixtures. Test the **release** compiler and packaged runtime in an empty environment outside the checkout. Do not rely on local debug output, inherited search paths or prebuilt Lean objects.

Preserve a dependency inventory and notices, build recipe, generation inputs, checksums, signer identity, signed provenance, verification policy, expected artifact subjects and replay kit. Rebuild twice on independent workers and compare generated semantic artifacts byte for byte. Explain and isolate nondeterminism in binaries and attestations. Verify that the signer and builder are authorized and the digest being admitted matches the signed subject. Use [SLSA build verification](https://slsa.dev/spec/v1.2/verifying-artifacts) and [NIST SSDF](https://csrc.nist.gov/projects/SSDF) as design references. No certification against either is implied.

## QA-08 · Go or no-go decision

An independent reviewer and the release owner sign the following decision for **each** profile, platform and claim. A narrower product may be separately proposed and requalified.

- [ ] Versioned scope and denominator frozen. Every required row has a rule, implementation, dependencies, discriminating tests, evidence status and reviewer. No unclassified required features.
- [ ] Every applicable required variant passes on the actual claimed path. Zero missing, skipped, quarantined, timed-out or unexplained outcomes. Required negative cases fail in the correct phase. An upstream defect requires documented independent adjudication and a new reviewed expectation, with original result preserved.
- [ ] Every requested certified claim checks at the declared anchor and direction with the expected statement, approved premises, closed dependencies and clean replay. No admission, unreviewed trust change or stale result. A conditional theorem is visibly conditional.
- [ ] All sentinel mutations detected. No unresolved wrong-answer, unsoundness, evidence integrity, data isolation or release-blocking reliability defects. Application, scale, supply chain, rollback and platform gates pass.
- [ ] A second operator reproduces the decision using only the replay kit, approved environment and release candidate. An altered runtime, helper, assumption, proof or deployed bundle fails the appropriate gate.

## QA-09 · Maintain validity after release

Publish a support window and compatibility ledger. Track failures by profile, rule and version, time to isolate, inconclusive rate, proof cost and user-reported discrepancies. No source upload by default. Assign owners for the compiler, runtime, proof kernel interface, suite adapters, host contracts and releases.

A suspected false certification triggers immediate suspension of affected attestations, preservation of the first witness and a search through reverse dependencies. Identify potentially affected customers and claims, communicate scope and mitigation through the release process, block compromised versions, restore a previously qualified combination where safe, and republish only after the regression, reproof and independent rerun. Practice this with a deliberately incorrect signed-zero rule and a stale helper before the first production release. A performance defect cannot silently change semantics or the evidence standard.
