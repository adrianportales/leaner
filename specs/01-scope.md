# 01 · Product requirements and semantic contract

**Design baseline · 16 December 2026.** This is a proposed target for Leaner. Local observations below come from reading this workspace. No test results or certification are asserted by this study.

## What users should be able to do

1. A TypeScript maintainer points Leaner at a locked project, names an entry and a verification profile, and gets a reproducible inventory of all reachable code, supported features, assumptions and blockers, down to original source locations.
2. A proof author imports stable Lean definitions, states a property about inputs, outcomes, effects and invariants, and follows any residual obligations back to TypeScript. The system can represent a nonterminating program without first proving it terminates.
3. A reviewer verifies the intended proposition independently, checks the translation and its assumptions, and reproduces the evidence from a clean environment.
4. A release engineer checks that the exact application and host configuration being shipped are covered. A change to a dependency, transformer, assumption, tool, model or theorem invalidates affected evidence.
5. A runtime maintainer adds a feature once, with a normative rule, executable interpretation, Lean correspondence, tests and a documented boundary. Downstream proofs show exactly which change broke them.

## Existing assets and migration risks

| Inspected here | Useful baseline | Gap to close |
|---|---|---|
| [Design](../docs/design.md), [Rust library](../src/lib.rs), [pure IR](../src/ir.rs) | One virtual strict module, deterministic declarations, typed scalar operations, continuations and folds | No project execution graph. The current pure IR has no explicit representation of exceptions, aliasing, nontermination or job order. |
| [Checker bridge](../src/check.rs), [adapter](../src/typescript.cjs), [module lowerer](../src/module.rs) | Rust driver with Node-hosted checker, JSON syntax facts and a depth limit | The bridge selects child fields, disables emit and uses an absolute `LEANER_TYPESCRIPT` override or a build-time directory to find TypeScript. Verify completeness, install portability and protocol compatibility. |
| [Model contract](../docs/semantics.md), [numeric model](../docs/numbers.md), [arithmetic](../Leaner/Runtime/Arithmetic.lean) | Kernel-reducible binary64, safe integer lemmas, explicit domains for well-formed strings, plain records and dense arrays | Independent arithmetic refinement, UTF-16 code units, identity, coercion, effects and inclusion of initialization in the claim. |
| [Quota](../examples/Proofs.lean), [rounding](../examples/NumberProofs.lean), [VS Code snapshot](../examples/vscode/README.md) | Stable proof fixtures, a real pinned source file and a useful counterexample to unsigned conversion | Proofs concern generated definitions. No theorem currently ties those definitions to source executions. The quota bound alone allows an allocator that always returns zero. |
| [Verification workflow](../.github/workflows/verify.yml), [npm scripts](../package.json), [audit](../test/audit-proofs.mjs), [Rust CLI tests](../tests/cli.rs) | Rust checks, Node fixtures, regeneration, Lean and Lake, an enumerated theorem audit, CLI failure checks | Ubuntu, Node 22 and a local development build leave gaps in platform and package qualification. Add independent theorem comparison, dependency closure and deployment evidence. |

## Definition of full support

**SC-01 · Fix a finite target.** Publish a versioned compatibility matrix. A cell specifies TS compiler and library bytes, language and module options, JS edition and optional clauses, loader, host API versions, platform constraints, observation policy and assurance sought. Bootstrap with the repository's [TypeScript 5.9.3](../package.json), ES2022 output target, ES modules, [Lean 4.19.0](../lean-toolchain) and the [2025 language specification](https://262.ecma-international.org/16.0/). The output target controls transformations. The language edition governs evaluation of the resulting bytes. Qualify current supported versions before a production decision, including separate work for [TS 7's native port](https://devblogs.microsoft.com/typescript/announcing-typescript-7-0/) and [ECMAScript 2026](https://262.ecma-international.org/17.0/). Record actual version and digest, never a floating tag.

**SC-02 · Define the source of truth.** For the main product, the meaning of a TS project is the behavior of the **actual JavaScript emitted by its identified build**, with its exact runtime dependencies and environment. Type checking, erased types, emitted helpers and loader choices are separate facts. This answers what the deployed code does even if the build has a defect. To claim a TS construct is translated correctly against a separate source specification, require a second proof of that construct's lowering. A pinned compiler, a source map and byte comparison alone cannot supply this proof. [TypeScript describes erasure](https://www.typescriptlang.org/docs/handbook/2/basic-types.html) and [explicit soundness tradeoffs](https://www.typescriptlang.org/docs/handbook/type-compatibility.html).

**SC-03 · Count the whole surface.** Maintain inventories at clause and operation granularity, including negative grammar cases, context-dependent early errors, every intrinsic and descriptor, host hooks and implementation choices. Enumerate every syntax kind and effective option from each TS version, with type-only, runtime, project, diagnostics or tooling disposition. Classify every runtime import, helper and dynamic dependency. Each row needs a stable ID, source and version, applicable profiles, dependencies, semantics, proof status, executable status, tests and owner. For example, passing array iteration cannot close array species or prototype lookup. The denominator includes unimplemented rows.

**SC-04 · Distinguish completeness claims.**

| Claim | Minimum evidence for every applicable row |
|---|---|
| TS front-end coverage | Correct acceptance, diagnostics, project graph, transformations, declaration artifacts, provenance and versioned option behavior. Purely static operations may end here. |
| Execution coverage | A well-defined Lean behavior for every in-scope emitted program and its dependencies, including abrupt, dynamic and nonterminating behavior. All applicable runtime conformance gates pass. |
| Translation coverage | Every supported emitted construct has a checked link from the declared semantic anchor to the Lean artifact. All assumptions and trusted stages are visible. |
| Source-level preservation | Independent source semantics and checked source-to-output correspondence, including transformations, for each claimed source row. A separate milestone from verifying an emitted artifact. |
| Host coverage | Complete, versioned API and behavior inventory for the named host surface. Abstract external services support conditional properties only. |
| Application verified | A named, independently reviewed property follows for all specified calls or interactions under the stated premises. Claims are per property. |

Reserve **full semantic translation** for closure of front-end, execution and translation coverage for the named versions, with every required language row included. Qualify the anchor explicitly. Reserve **fully verified source translation** for additional source-level preservation. Never call a subset, a count of accepted files, or proof work on selected exports full language support. Arbitrary package code can be translated recursively. Arbitrary native extensions and remote systems need their own semantics or contracts. There is no finite completion date for all future hosts and versions.

**SC-05 · Make rejection useful.** A narrower profile may reject a feature consistently with a source-linked diagnostic. In a full profile an unimplemented required feature is a release blocker, even if safely rejected. Separate invalid input, unsupported profile, unknown dependency, violated assumption, model failure, failed proof and exhausted resources. No placeholder result, dropped effect, implicit trust, or automatic switch to a weaker profile.

## Verification profiles

These are proposed products, each with explicit scope. A profile can have a tested implementation before it has a preservation theorem.

| Profile | Included observations and constraints | Example qualification target |
|---|---|---|
| **Pure** | Caller-established plain data, ordinary built-ins, unobservable allocation identity, successful module initialization established or assumed by name, total return. Preserve existing restrictions until discharged. | Existing examples with certified links, including binary64 and the exact quota policy. |
| **Core** | Closed single-agent JS programs with declared edition rows. Include heap, exceptions, control, standard library, script/module evaluation and observable interactions. Initial subsets carry an explicit row list. | Cyclic state, user-defined iterators, inherited properties and live imports. |
| **Host** | Core plus a named loader, scheduling model, API inventory, external protocol, and admissible environmental choices. | A specific Node ESM/CJS package profile. Bun and web profiles are separately qualified. |
| **Full edition** | All required clauses for the stated edition, including runtime compilation and shared memory. Record optional Annex B and normative-optional choices, required host behavior and any applicable internationalization edition. | Independent closure review of every mandatory row, including interactions. |

Do not interpret a pure theorem in an unrestricted Core context without proving the boundary. Do not equate Node's [type stripping](https://nodejs.org/download/release/v24.20.0/docs/api/typescript.html) or Bun's transpiler with the pinned TypeScript build. Each direct execution route requires its own artifact or semantics.

## What is observable

**SC-06 · State the experiment.** Fix the entry (script, module, exported call, callback protocol or long-running service), initialization history, receiver, argument graph, realm, capabilities and model of the external world. A program that throws before export acquisition has no successful call in that execution. Include repeated calls and reentrancy if callers can retain state. Specify who may mutate reachable data between steps.

**SC-07 · Relate behaviors.** Compare primitive tags and values, exact UTF-16 units, both zero signs, NaN by the relevant language operation, raw bytes when accessible, reachable object graph up to a consistent identity renaming, descriptors, prototype and private state through allowed observations. Include mutation visible to callers, completion and exception payload, I/O order and data, job order where guaranteed, and possible future interactions. Compare closures by behavior across admissible calls. Raw addresses, GC timing, CPU cost, stack traces and engine error wording are excluded only where the profile prevents programs observing them or models their possible values. No hidden normalization of inspected text, timing or stack data.

**SC-08 · Account for uncertainty.** Model an execution as a finite outcome with a trace or an infinite run with observable prefixes and possible silent divergence. Represent suspension, host exit and a genuinely quiescent pending operation distinctly. Compare sets of permitted behaviors for nondeterminism, constraining time, randomness, scheduling and implementation-defined choices explicitly. A finite interpreter budget expiring is inconclusive. A mathematical proof of termination assumes stated resources. Concrete deployment resource bounds require separate evidence.

**SC-09 · Report evidence on independent axes.** Every result declares the anchor (generated definition, formal JS tree, JS bytes or TS source), model/version, checks completed, observation set, assumptions, translation direction, theorem identities, and whether the deployed artifacts match. A tested result may lack a theorem. A checked theorem may depend on a premise the deployment never enforces. A bounded result states its bound. A disproved claim supplies a replay or proof of failure. A timeout produces unknown. The [proof rules](06-proofs.md) define promotion.

**SC-10 · Preserve the developer workflow.** Keep translation offline and nonexecuting, inventories usable without Lean, deterministic diagnostics, human-maintained proofs separate, exact freshness and atomic publication. Make the stronger verification request explicit. Preserve the legacy CLI meaning until a versioned migration. Expose the smallest unsupported dependency chain and concrete remediation.

**SC-11 · Require continued assurance.** Every feature ships with traceability through specification, semantic rule, implementation, negative and interaction cases, proof or explicit evidence limit, performance sample and regression owner. A second reviewer signs off semantic and trust changes. Re-run qualification on any changed dependency of a claim. Keep prior evidence addressable by digest and revoke it when a soundness defect is confirmed.

## Hard limits on the contract

A translator can represent unrestricted recursion and dynamic code. It cannot always decide termination or synthesize all true program properties. Proof search may need invariants, external contracts and human lemmas. Distinguish this from inability to translate a program. Tests sample implementations. They cannot establish the universal statement relating two semantics. A kernel proof checks a formal proposition. Reviewers must still validate the model, specification, chosen artifact, environmental assumptions and correspondence to reality.
