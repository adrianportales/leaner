# Leaner production implementation plan

> Historical compiler design. See the [Lean 4 runtime roadmap](09-roadmap.md) for current priorities.

**Goal** — Deliver reproducible, proof-oriented TypeScript translation in useful increments and close the full language and source-preservation inventories without overstating intermediate releases.

**Architecture** — Retain the Rust driver, versioned TypeScript adapters and Lean 4. Capture the actual executable graph. Define its semantics independently, lower it to a Lean program, check translation evidence and provide proved readable views where possible.

**Technology** — Rust and Cargo, TypeScript with its matching compiler host, ECMAScript reference engines, Lean and Lake, isolated corpus workers and independent replay.

**Specifications** — [Scope](01-scope.md) · [TypeScript](02-typescript.md) · [Compiler](03-compiler.md) · [Runtime](04-ecmascript-runtime.md) · [Host](05-modules-and-hosts.md) · [Proofs](06-proofs.md) · [External suites](07-external-suites.md) · [Qualification](08-qualification.md).

Start with the [first work packages](legacy-work-packages.md). A checkbox is a reviewable delivery outcome. Later work involving multiple language clauses expands into one review per rule family using the feature procedure below. No checkbox is marked complete by this planning study.

## Global constraints

- Bootstrap with TypeScript 5.9.3, ES2022 output, ESNext modules, ECMA-262 2025 and Lean 4.19.0. Qualify each upgrade independently. The roadmap does not require old toolchains for the lifetime of the product.
- Never execute input at translation time, infer a runtime invariant from a type annotation alone, or publish a partial result. Preserve legacy compatibility until a reviewed transition.
- Every release names its supported rows, observation relation, anchor, assumptions, assurance level and toolchain. Missing evidence narrows or blocks the claim.
- The first targets are actual emitted artifacts. Work on independent TS semantics starts early and remains a separate proof obligation.
- Complete testing, security, proof quality and operating procedures evolve with each milestone. Apply [QA-08](08-qualification.md) at every production promotion.

## Review focus

| Failure that could survive a happy path | First mandatory discriminator |
|---|---|
| Correct theorem, stale deployment | M1 changes a transitive implementation but keeps its declaration and the root source unchanged. |
| Correct theorem about an easier property | M2 adds a tautological replacement statement. M3 replaces the quota allocator with constant zero. |
| Apparently pure field read invokes code | M3 rejects the invalid data relation. M5 observes a getter that mutates its receiver and throws. |
| Reordering suppresses initialization failure | M4 contrasts a valid function cycle with an uninitialized import. |
| One successful run hides other schedules | M8 requires an allowed alternate completion and rejects an impossible order. |

## People, estimates and critical path

These are planning estimates, **not measured project velocity**. One person-month means roughly one full-time engineer for one month including review and tests. The ranges represent an explicit investment hypothesis to revisit after M2. They assume reuse of the existing Rust compiler, TypeScript tooling and numeric runtime. They include test and proof engineering within each slice. They exclude formal verification of V8, JavaScriptCore, operating systems, every external package, or every third-party build pipeline.

A credible starting team has two compiler engineers, two Lean specialists including a semantics lead, one JS runtime engineer, one conformance engineer and one release/platform engineer. Plan independent review by someone other than each rule's author. At broad language coverage, grow toward 10–14 contributors with additional proof, runtime and host expertise. Smaller teams should reduce simultaneous work and keep the same gates.

| Investment decision | Indicative effort | Planning interpretation |
|---|---:|---|
| M0–M2 · Trustworthy first translation | 15–28 person-months | About 3–6 elapsed months for the initial team if roles are staffed. Validate certificate size and adequacy before expanding. |
| M3 · Restricted production candidate | 28–55 additional person-months | Plan roughly 9–18 months cumulative for a first useful release, conditional on proof and pilot scope. A narrow bigint release can precede numeric closure under its own inventory. |
| M4–M6 · Projects and stateful packages | 75–155 additional person-months | Multi-team work. Build the minimal object model in parallel with project linking. Do not advertise broad ecosystem compatibility from this stage. |
| M7–M9 · Libraries, jobs and a selected Node surface | 115–245 additional person-months | Several specialist streams. Estimate each additional host pack separately from its inventory. |
| M10–M12 · Open language, full source correspondence and closure | Research program, no defensible completion date yet | Fund feasibility work per family and re-estimate against remaining clause counts and proof throughput. Full coverage is a multi-year objective, potentially much longer. |

Reserve about 20% of team capacity for toolchain updates, incident response, reviews across teams and support after the first release. Calendar estimates cannot be obtained by dividing aggregate effort by headcount alone. The rate of independent semantic review and the longest sequence of dependent proofs set hard limits.

**Critical path.** Establish evidence identity → capture executable bytes → validate one complete translation → generalize semantics and proof rules → close demanding real packages → close edition and host inventories. Numeric conformance, corpus work and source-rule design can start in M0. Projects and mutable state can branch after M2. Async module closure waits for both module and job semantics. Shared memory needs the event and byte models. M11 runs alongside feature development from M2.

## M0 · Make the baseline reproducible

**Lead** Release engineering with conformance. **Dependencies** None. **Estimate** 2–4 person-months. **Work** SC-01–05, SC-09–11, CP-01, RT-01, SU-01–03, QA-01, QA-05–07.

- [ ] Reproduce the Rust library, CLI, packaged numeric runtime, Node fixtures and checked-in Lake examples on a clean worker. Record exact tool versions, digests, known limitations, missing checks and performance.
- [ ] Freeze profile, evidence vocabulary, capability register and supported entry scenarios. Start a clause inventory and a holdout selection policy. Register every existing acceptance and refusal.
- [ ] Establish isolated runner boundaries, suite provenance, observer self-tests, immutable expected results and severity policy. Inventory TypeScript and Test262 without importing their expectations blindly.

**Exit.** Two independent clean reproductions agree or expose a documented blocker. The report detects stale fixtures, missing Lean, empty test selection and an unapproved axiom. No new preservation claim.

## M1 · Capture what the project actually ships

**Lead** Compiler. **Depends on** M0. **Estimate** 5–9 person-months. **Work** TS-01–11, TS-19, CP-02–04, CP-09–10, MH-01, SU-04, SU-06, QA-02.

- [ ] Add canonical snapshot, compiler protocol, sealed resolver and exact TypeScript program emit for one closed module, then an explicit relative import. Keep compatibility mode unchanged.
- [ ] Add artifact identity, declaration versus executable closure, failed lookup records, diagnostics and inventory-only reporting. Expose unsupported modules without pretending they can execute.
- [ ] Build the direct runtime observation codec and initial 133 numeric checks in [SU-06](07-external-suites.md). Reconstruct the three TS enum baselines and compare full emit against independent reference invocation.

**Exit.** Change an inlined enum, helper, negative probe, export condition or transitive implementation and see dependent evidence invalidate. Restore original inputs and reproduce byte-identical semantic artifacts. Tamper with a map and verify that it cannot alter program semantics.

## M2 · Check the first end-to-end preservation theorem

**Lead** Semantics and proof. **Depends on** M1 for integration. **Estimate** 8–15 person-months. **Work** SC-06–09, CP-04–08, RT-02–04 and slices of RT-06, RT-09–13, MH-02, PF-01–09, QA-03.

- [ ] Specify one exported, strict, single-module boolean operation with no imports. Validate byte decoding and parse witness for this grammar, declaration instantiation, argument binding, return and observation. Add a distinct bigint branch case.
- [ ] Build the independent source relation, core transitions, bounded execution lemmas and first certified readable view. Keep the trusted-parser result separate until the byte link checks.
- [ ] Compare an independently written desired theorem to the generated proof closure. Prove that the checker implies the declared result. Reject token, binding, target body, premise and statement mutations.
- [ ] Prove the first annotated-parameter erasure rule in a separately specified TS fragment. Compare it with the project behavior claim and record additional assumptions.

**Exit.** A reviewer can replay one exact JS-byte-to-Lean claim and a useful application proposition without trusting the Rust lowering or printer. Publish checker coverage, proof size, cold and incremental time, failure localization and remaining trust. Stop feature expansion if the only checked result is about the compiler's own output.

## M3 · Release a useful Pure profile

**Lead** Runtime and proof. **Depends on** M2. **Estimate** 28–55 person-months. **Work** CP-06–10, TS-08, TS-10, TS-13, RT-05–15 for admitted operations, RT-18, RT-20, PF-03–09, SU-06–07, QA-03–09.

- [ ] Extend certified lexical binding, scalar expressions, joins, direct calls, conditional early returns, immutable data and restricted folds. Prove the precise quota policy and its distinguishing counterexample.
- [ ] Establish independent numeric rounding and operator correspondence. Add [Numbers](../examples/Numbers.ts), signed-zero and integer-mode counterexamples and the [pinned VS Code module](../examples/vscode/uint.ts). Partition the profile explicitly if some operators remain unproved.
- [ ] Make caller obligations visible. Require proofs or named conditions for getter-free data, stable iteration, array bounds, string well-formedness and module initialization. Add contract workflows, proof explanations and certified artifact replay.
- [ ] Qualify packaged releases on the supported platform matrix, complete real-module trials, review release security and rehearse invalidation. Publish only the rows that passed their predeclared gates.

**Exit.** Every Pure pilot claim rechecks from exact bytes with its assumptions. Boundary violations and stale deployment are detected or visibly outside an explicitly conditional claim. Pass QA-08. If numeric correspondence remains open, the full original numeric surface stays experimental.

## M4 · Close project graphs and synchronous ES modules

**Lead** Front end and linker. **Depends on** M2, can overlap M3. **Estimate** 15–30 person-months. **Work** TS-02–07, TS-09–12, TS-18–19, CP-03–05, CP-09, MH-01–02, SU-04–05.

- [ ] Implement project references, declaration closures, mixed inputs and resolver combinations in order of the project corpus. Reconcile full compiler baselines against the captured file graph.
- [ ] Model script and ES module records, environments, loading, linking, live cells, namespace behavior and cyclic initialization. Lower cycles to data, preserving execution order.
- [ ] Verify import elision, re-exports, helper insertion and closed lazy-load alternatives. Exercise cycle, diamond, ambiguity and failure fixtures. Defer actual asynchronous load execution to M8.

**Exit.** A proof spans an imported implementation with mutable live binding. A cycle with an early read fails in the expected phase before unrelated side effects. Clean and edited project builds agree.

## M5 · Support effectful sequential programs

**Lead** Runtime. **Depends on** M2, integrates with M4. **Estimate** 30–60 person-months. **Work** RT-02–15, RT-18, CP-05–08, PF-02–07, SU-05–07.

- [ ] Complete tagged values and conversions, UTF-16 code units, lexical cells, general expression order and abrupt completions. Extend from bigint and binary64 to mixed dynamic values.
- [ ] Add heap, ordinary property methods, construction, calls, closures and recursion. Test reentrancy and exception-visible writes. Add state relations, alias proofs and frame rules.
- [ ] Add labels, switches, all loop exits, destructuring, sparse arrays, iteration and close, try/catch/finally, divergence and termination measures. Add a partial-correctness example that fails a total-correctness request.
- [ ] Run unmodified eligible Test262 scripts across modes with actual assertion harness semantics. Add generated interaction cases and a stateful real component.

**Exit.** Two functions share a captured counter. One mutates and throws, the other observes the new state. Prove the desired state transition and preservation of a disjoint object. Distinguish budget exhaustion from a language exception.

## M6 · Translate packages with runtime-bearing TypeScript

**Lead** Compiler and host integration. **Depends on** M4 and M5. **Estimate** 30–65 person-months. **Work** TS-12–18, TS-20, RT-16–18, MH-01–04, CP-07–10, PF-05–07, SU-04, SU-08–09.

- [ ] Add construction, private state, inheritance, exotic objects, proxies, reflection, realm identity and required built-ins. Check field initialization, class replacement, traps, receiver and source reflection.
- [ ] Cover enum and namespace materialization, declaration merges, field modes, decorator families, JSX producers, metadata, polyfills, helper resolution and downlevel transforms. Mark dependencies on jobs and library rows explicitly.
- [ ] Add CommonJS wrappers, cache and cycles, ESM interop, node-style package conditions and JSON modules. Qualify project entry acquisition across packages.
- [ ] Build a separate TS 6/7 admission and capture path and an edition-delta inventory. Record what native compiler evidence is available independently of the old API. Repeat this track for current supported toolchains at each release.

**Exit.** A real package with mixed modules and generated helpers passes full project comparison and a cross-module effect property. Hidden helper replacement, hostile accessor and decorator substitution fail the appropriate checks. No claim for unclosed transformation combinations.

## M7 · Complete the core library and protocols

**Lead** Runtime specialists. **Depends on** M5, M6 for full exotic interactions. **Estimate** 45–95 person-months. **Work** RT-14–25, SU-06–07, SU-10, PF-06, QA-03–05.

- [ ] Split intrinsic and descriptor tables by object family. Deliver generators, iterator helpers, collections, species and subclass behavior with protocol overrides.
- [ ] Close text operations, Unicode tables, regular expression parsing, captures, matching, replacement and object protocols. Review the independent mechanization's edition gaps.
- [ ] Deliver JSON, dates, numerical intrinsics, locale-sensitive operations under pinned policies, binary storage, transfer, typed arrays and views. Test each member and its dependence on mutable intrinsics.
- [ ] Reconcile Test262 built-in and internationalization cases, TestFloat, Unicode and relevant WPT data. Keep async protocol rows open until M8 and shared rows open until M10.

**Exit.** Each promoted family has member-level coverage including exceptions and altered prototypes. Prove a record-processing pipeline and byte-view alias property. Run holdouts and the performance campaign. No single aggregate built-ins percentage closes a missing family.

## M8 · Follow every permitted asynchronous path

**Lead** Semantics and host. **Depends on** M4–M5 and relevant iterator/call rows from M7. **Estimate** 25–50 person-months. **Work** RT-19, TS-17, MH-03, MH-05–06, MH-10, PF-02–07, SU-07–09.

- [ ] Add promise jobs, resolution, thenables, combinators and rejection tracking. Distinguish host checkpoints. Extend with async functions, iterators, generators, cancellation contracts and resource disposal.
- [ ] Close top-level await and dynamic import, including failures, pending cycles and repeated requests. Verify async helpers and disposal order across target options.
- [ ] Implement replay and bounded schedule exploration separately. Prove an all-schedules safety property. Require explicit fairness for any liveness conclusion.

**Exit.** Recover both allowed results of a controlled two-completion race and reject a schedule that reverses ordered reactions. Prove cleanup on the permitted completion paths. An unresolved promise cannot satisfy a success request.

## M9 · Qualify a named production host

**Lead** Host integration and operations. **Depends on** M6–M8 for the selected APIs. **Estimate** 45–100 person-months for an initial Node surface.

- [ ] Implement MH-07–10, initially Node module loading, Buffer, events, path, timers and selected streams and file operations. Close every reachable API or make external dependencies explicit. Inventory additional Node APIs and give each a separately sized backlog item.
- [ ] Run the original Node host tests and distinguish derived fixtures. Add Bun as a portable differential control and qualify selected Bun and web contracts independently under SU-08–10.
- [ ] Complete service pilots, host policy and assumption checks, cancellation and restart cases, release attestations, revocation exercise and operational ownership under QA-04–09.

**Exit.** QA-08 passes per advertised host surface. A misconfigured loader, altered native contract or changed environment fails deployment admission. Continue additional host packs using the same gates. A limited Node product does not imply complete Node or Bun compatibility.

## M10 · Handle open and concurrent language behavior

**Lead** Language research. **Depends on** M5–M8 for integration. Start feasibility studies after M2. **Work** RT-26–29, MH-09–10, CP-04, PF-02–06, SU-05, SU-07.

- [ ] Extend the checked parser to dynamically created code, all function goals, direct and indirect eval, sloppy environments, legacy and optional sections under their correct host policies.
- [ ] Model weak liveness, retained references and arbitrary legal cleanup behavior. Prove the abstraction direction before permitting safety claims.
- [ ] Integrate agent clusters, transfer, shared buffers, memory-event validity, wait/notify and host synchronization. Compare bounded litmus outcomes to the language memory rules and retain proof obligations for unbounded behavior.

**Exit.** Independently review a lexical capture proof, retention and cleanup alternatives, and an impossible memory outcome. Publish open research gaps. Dynamic code and shared memory remain required for full edition closure.

## M11 · Close the independent TS source link

**Lead** Formal methods and TS compiler. **Starts** M2, advances with M3–M10. **Work** TS-07–18, CP-04–08, PF-01–09.

- [ ] Define source grammar, binding, erasure and required static judgments independent of the executable producer. Prove decoding and source identification for supported inputs. Clearly isolate compiler-derived facts that remain trusted.
- [ ] For each emit configuration validate initialization, evaluation order, helpers, receivers and module identity, including decorator, JSX, async and downlevel transforms. Check composition across files and upgrades.
- [ ] Generate source-to-artifact theorems or a diagnosed unsupported correspondence. Reconcile discovered compiler deviations with reviewed policy without weakening the specification to fit the implementation.

**Exit.** Every required source family and composition has independent semantics and checked correspondence for the advertised matrix. Keep valid JS artifact proofs when a source claim fails. Do not claim a general theorem of TS type soundness.

## M12 · Audit completeness and maintain releases

**Lead** Independent assurance and release owners. **Depends on** all applicable work above. **Work** SC-01–11, TS-18–20, RT-01, RT-30, SU-01–11, QA-01–09.

- [ ] Diff the full versioned inventories against the selected specifications, compiler, runtime and test suites. Review normative prose, host choices, optional requirements, missing test cases and higher-order interactions. Reconcile every omission.
- [ ] Perform independent semantics review, statement and kernel replay, original-suite runs, application holdouts, deployment verification and operational drills. Require [the complete decision record](08-qualification.md).
- [ ] Publish an exact coverage and assurance statement for each supported cell, including upgrade support and exclusions. Repeat M0 impact analysis and all affected gates at each revision.

**Exit.** Full-edition and independent-source claims follow [SC-04](01-scope.md) separately. Every mandatory row has closure evidence. Missing required proof, grammar production, behavior or unclassified test prevents the corresponding completion claim.

## Feature procedure for each remaining inventory row

1. Name the owner, edition clause, source options, entry profile, dependencies, relevant research and observation. Locate the responsible compiler layer and runtime operation. Resolve every prerequisite or mark the feature blocked.
2. Lock a positive witness, a near miss, an interaction and an adverse change. Observe the unimplemented rejection or wrong result. Establish the oracle independent of the proposed implementation.
3. Review the reference rule and theorem statement before lowering. Implement the representation, transitions, diagnostic boundaries and source origins as one small reviewable change.
4. Check the interpreter relation, lowering evidence, view premises and any TS source rule. Exercise exact outputs, failure paths, proof changes and real consuming imports.
5. Re-run the relevant upstream variants, mutation control, resource checks and incremental invalidation. Independent review records the precise claim achieved and any residual trust.
6. Update coverage, compatibility, diagnostics, migration guidance, examples and evidence digests. Promote only when dependencies and release policy permit it. Preserve the previous evidence for rollback.

## How to re-estimate without losing scope

At M2, M3 and quarterly thereafter, stratify remaining operations by pure, stateful, host-interacting and new research obligations. Record median and upper-quartile time to **independently reviewed closure** per class, including proof work, integrations, fixture preparation and review queues. Multiply by the audited remaining rows, account for shared prerequisites once, add measured rework and maintenance, and schedule against the dependency graph and specialist capacity. For classes without representative closures, fund two time-boxed experiments first. If neither produces a credible proof approach, report the precise blocker and continue shipping narrower qualified profiles. Keep the target inventory intact.
