# First implementation work packages

> Historical compiler design. See the [Lean 4 runtime roadmap](09-roadmap.md) for current priorities.

**Goal** — Reach a reproducible, independently checked translation of one small TypeScript module, then transfer a nontrivial property of an existing example. These are proposed tasks and test specifications. None have been implemented by this plan.

**Architecture** — Add project capture and an evidence pipeline next to the existing single-file translator. Run conformance controls independently of the proof checker. Use a narrow formal grammar for the first proof and expand only by reviewed rules.

**Technology** — The locked Rust, Node/TypeScript and Lean/Lake baseline from [the roadmap](legacy-roadmap.md). The proposed paths below describe responsibilities for future work. Preserve existing APIs.

## Global constraints

Each item begins by establishing the independent expected observation and demonstrating that the current system lacks the requested check. Implement only its scoped behavior. Re-run the focused positive and adverse cases, existing regressions, relevant Lean targets and freshness checks. Record the review result and evidence digest before the next dependent item proceeds. No new theorem earns trust from a passing comparison alone.

## Review focus

An implementation must catch stale executable dependencies, accidental host execution, loss of a signed zero, a proof attached to a neighboring definition and a proof with a changed precondition. The owner of each control is identified below.

## M0 · Evidence and corpus foundation

### W01 · Reproduce the current product

**Owner** Release engineer. **Inputs** [Rust manifest](../Cargo.toml), [Node scripts](../package.json), [Lake targets](../lakefile.toml), [CI](../.github/workflows/verify.yml). **Paths** Existing workflow, `test/support.mjs`, `tests/cli.rs` and proposed `tests/installation.rs`. **Covers** CP-01, QA-01, QA-07.

- [ ] Record current outcomes for every existing example and expected rejection, including diagnostic code and position. Identify which binaries execute for each test, which tests skip without Lean and which modules the built-in verifier embeds.
- [ ] Compare two fresh workspaces and an installed release binary outside the build directory. Include a checkout with non-ASCII characters, an unrelated current directory and an explicit TypeScript installation. Compare library and CLI outcomes under aligned options.
- [ ] Produce **BaselineReport** with tool identities, environment, input and output digests, per-command outcomes, required versus skipped checks, proof roots, timings and memory. Missing Lean, a changed runtime file or an incorrect checker installation must fail the appropriate lane. Do not change expected results to match a discrepancy.

### W02 · Define the first capability record and claim

**Owner** Semantics lead with application reviewer. **Depends on** W01 for baseline status. **Paths** Proposed `specs/coverage/` register and `tests/claims/` fixtures. **Covers** SC-01–11, RT-01, PF-01–02.

- [ ] Establish **ProfileRecord** with stable key, exact version matrix, supported rows, input relation, observation, host choices and maximum assurance per row. Establish **ClaimRecord** with anchor, direction, entry identity, proposition, assumptions, allowed trust, dependencies and requested evidence.
- [ ] Enter one strict ES module containing one exported function with one boolean argument and a single negated return value. Restrict the first certificate to that language fragment. Initialization must succeed and the call must return normally with the opposite boolean, without observable writes or external events. A second call on the returned value restores the input.
- [ ] Include three refusal controls covering a captured outer mutable cell, a non-boolean argument outside the input relation and a changed module entry. Label whether each is a language-profile rejection, an input outside the domain or a stale claim. Verify the report cannot represent a merely elaborated module as a proved translation.

### W03 · Lock corpora and worker isolation

**Owner** Conformance and platform engineers. **Depends on** W02 vocabulary. **Paths** Proposed `test/corpus/` and `test/workers/`. **Covers** SU-01–05, QA-02, QA-06.

- [ ] Create a **CaseRecord** inventory for the pinned TS enum cases, the four division tests and numeric table, one module-resolution negative, one async completion case and one host case. Retain original and variant identities, expected phase, harness dependencies, notices, provenance and selection reason.
- [ ] Define distinct controls for upstream execution, direct Lean operation, generated Lean and project differential. Record one applicable missing variant to demonstrate that a partial run cannot pass.
- [ ] Validate read-only capture and isolated execution policies using benign sentinel files and synthetic input. A package lifecycle hook or module initializer must never execute during analysis. Test missing harness, wrong negative phase, leaked global, timeout, worker crash and unexpected extra output.

### W04 · Establish the proof audit boundary

**Owner** Lean engineer independent of the translator. **Depends on** W01–02. **Paths** [Current audit](../test/audit-proofs.mjs), proposed `Leaner/Check/Claims.lean` and `tests/claims/`. **Covers** PF-08–09, QA-08.

- [ ] Inventory existing theorem roots and expected statements for the three example projects and their dependencies. Make coverage of the **requested set** explicit. A list generated solely from successful proofs is incomplete by construction.
- [ ] Check the intended proposition, identifiers, transitive definitions and allowed axioms against a separately controlled statement. Test omitted root, changed premise, proof of a sibling definition, unapproved axiom and a stale compiled module.
- [ ] Produce **ProofReport** with per-root statuses, assumption records and toolchain identity. Verify cleanup and replay in a clean environment. Existing results stay at generated-definition scope.

## M1 · Build capture and independent comparison

### W05 · Canonical snapshots and transport

**Owner** Rust compiler engineer. **Depends on** W02–03. **Paths** Proposed `src/project/snapshot.rs`, `src/evidence/codec.rs`, `tests/snapshot.rs` and `Leaner/Check/Decode.lean`. **Covers** TS-01–03, CP-02–03.

- [ ] Specify golden bytes for a minimal project including BOM and CRLF variants, a supplementary character, an absent lookup, a lockfile and two alias paths. Include malformed lengths, duplicate keys, an ID cycle and an unknown schema version.
- [ ] Deliver **ProjectSnapshot** and the envelope in [CP-02](03-compiler.md). Separate raw file identity, logical path identity and runtime path observations. Exercise the same vectors in every participating decoder.
- [ ] Confirm independent capture in two directories matches when paths are unobservable. Confirm changed bytes or resolution facts invalidate the snapshot. An undeclared read yields a policy error.

### W06 · Project checker and executable capture

**Owner** TS compiler engineer. **Depends on** W05. **Paths** [Adapter](../src/typescript.cjs), [bridge](../src/check.rs), proposed `src/project/emit.rs` and `test/project-emit.test.mjs`. **Covers** TS-04–10, TS-12–13, SU-04.

- [ ] Reconstruct a strict project, a two-file relative import, a cross-file const enum and a project with an invalid dependency. Establish independent compiler diagnostics, emitted bytes, write order and maps.
- [ ] Deliver **FrontendFacts** and **EmitBundle** without modifying the compatibility virtual host. Keep compiler results distinct from the product admission policy. Pin effective compiler/library bytes and all helper origins.
- [ ] Compare all captured outputs with a separate clean compiler invocation. Require different records for an erased and a preserved enum, denied emit, declaration-only project and dependency diagnostic. Missing output cannot count as an empty successful program.

### W07 · Runtime closure, freshness and atomic publication

**Owner** Compiler and release engineers. **Depends on** W06. **Paths** Proposed `src/link/plan.rs`, `src/evidence/manifest.rs`, [CLI](../src/main.rs) and `tests/deployment.rs`. **Covers** TS-06, TS-11, TS-19, CP-09–10, MH-01.

- [ ] Begin with explicit-extension, closed ES modules. Enumerate requests in actual emitted code. Record unresolved requests as blockers for closure and display the importer chain. Restrict the first certificate to the import-free case.
- [ ] Produce **LoadPlan** and **ArtifactManifest** with executable graph, origin table, policies, dependencies and requested disposition. Include synthetic helper dependencies even if no source import named them.
- [ ] Alter a resolved implementation behind an unchanged declaration. Change a previously missing package path, a condition or a helper. Require stale status in each case. Simulate cancellation before publication, two simultaneous writers and an aliased destination. The previous complete bundle must remain usable only by its own digest.

### W08 · Independent numeric comparison

**Owner** Runtime conformance engineer. **Depends on** W03, W05 for direct tests and W06–07 for project tests. **Paths** [Number differential suite](../test/number-differential.test.mjs), [bitwise tests](../test/number-bitwise.test.mjs), proposed `test/corpus/numbers/`. **Covers** RT-05, SU-06, QA-02–03.

- [ ] Verify the locked input counts, 23 numbered division observations and 110 signed and unsigned conversions. Keep the nonnumeric table row visible for later coercion coverage. Preserve expression grouping and original row identity.
- [ ] Compare each applicable result first with the direct Lean primitive, then with a generated module. Use independent expected words. Check a kernel-reduced sentinel set including both zero signs, overflow and underflow.
- [ ] Inject a flipped sign, a missing row and a reordered nested division in separate controls. Require distinct failures. Keep interpreter, kernel, project and upstream results separate. Expand to a locked TestFloat campaign after the observer is trusted.

## M2 · The first preservation argument

### W09 · Reference grammar and byte witness

**Owner** JS semantics engineer. **Depends on** W02, W05–07. **Paths** Proposed `src/js/witness.rs`, `Leaner/Source/Grammar.lean`, `Leaner/Source/Check.lean`, `tests/parse_witness.rs`. **Covers** CP-04, PF-04–05.

- [ ] Freeze the exact emitted fixture from W02. Specify its valid byte decoding, token positions, allowed trivia, module goal, declaration, parameter, return expression, binding scope and static checks. Record edition clauses.
- [ ] Produce a **SourceTree** with a parse derivation. Prove successful checking implies the chosen grammar and static judgments for those bytes. Require full consumption and correspondence between token text and resolved variable.
- [ ] Change a token, insert a newline after return, introduce a second statement, swap the parameter binding or append an undisclosed module. A stale witness cannot validate. Distinguish a valid program outside the narrow grammar from a JS syntax error.

### W10 · Reference behavior, core and runner

**Owner** Lean semantics engineer with Rust lowerer owner. **Depends on** W09 grammar. **Paths** Proposed `Leaner/Source/Eval.lean`, `Leaner/Core/Step.lean`, `Leaner/Core/Run.lean`, `src/core/lower.rs`. **Covers** RT-02–04, CP-05–06, MH-02, PF-03–04.

- [ ] Define declaration instantiation, export lookup, application, parameter cell, boolean negation, return completion and observation for this module. Fix a valid initial realm and receiver, exact arity and absence of external calls.
- [ ] Define the corresponding **CoreProgram**, its well-formedness check and a bounded runner separate from source evaluation. Prove progress, state preservation, finite-run soundness and replay with sufficient budget.
- [ ] Check both boolean inputs, the repeated-call property and no visible effects. An insufficient budget yields an incomplete prefix. A malformed control edge fails validation. A source branch with unsupported effects cannot be certified by deleting it.

### W11 · Validate the translation and readable definition

**Owner** Proof engineer independent of Rust lowering. **Depends on** W04, W10. **Paths** [Emitter](../src/emit.rs), proposed `Leaner/Check/Lower.lean`, `Leaner/Check/Pure.lean` and `tests/claims/Boolean.lean`. **Covers** CP-07–08, PF-01–05, PF-08–09.

- [ ] Generate a **RuleWitness** mapping each source node to checked steps and an optional readable boolean definition. Prove a general checker-soundness lemma for the admitted grammar, including the result and effect relation.
- [ ] Compose the byte witness, source semantics, instruction preservation and identity of the actual imported Lean body. Prove total, exact agreement and transfer the double-call property.
- [ ] Independently change the instruction, generated body, claim statement, proof dependency, entry and numerical policy in the bundle. Reject a wrong artifact even if a changed theorem is true. Measure checker time, elaboration, proof size, trusted declarations and source diagnostic quality.

### W12 · Demonstrate expansion and decide whether to scale

**Owner** Joint compiler and Lean leads. **Depends on** W08 and W11. **Paths** Proposed `Leaner/Source/TypeScript.lean`, `Leaner/Check/Erasure.lean`, [quota example](../examples/Quota.ts) and separate proof fixtures. **Covers** TS-10, RT-06, PF-06–07, QA-04.

- [ ] Specify the annotated boolean source independently and validate erasure without relying on the same emitter for the expected tree. Retain the artifact claim independently. Repeat with a bigint helper using comparison, branches and early return.
- [ ] Transfer the exact grant policy for arbitrary bigint inputs within the stated resource model. Include negative, zero and very large operands. Prepare the stronger [quota brief](06-proofs.md) as the M3 acceptance test, keeping list iteration assumptions explicit.
- [ ] Review the cost and trust of the second feature. If checks scale badly, benchmark local certificates against a verified functional lowerer and term sharing. If source validation fails, preserve the weaker valid claim. If the JS artifact certificate fails, solve it before expanding the certified product.

## Evidence to bring to the M2 decision

Provide BaselineReport, ProfileRecord, ClaimRecord, CaseRecord inventory, exact ProjectSnapshot, FrontendFacts, EmitBundle, LoadPlan, SourceTree, CoreProgram, RuleWitness, ArtifactManifest and ProofReport. Include one successful replay and one isolated failure at every boundary, measured costs, a reviewed trust ledger and the next scoped operation counts. A reviewer who never ran the compiler must be able to identify the **precise program, property, premises and highest supported conclusion**.
