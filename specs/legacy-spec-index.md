# Leaner · TypeScript to Lean for proof and verification

> Historical compiler design. See the [Lean 4 runtime roadmap](09-roadmap.md) for current priorities.

**Research and engineering plan · 16 December 2026**

These documents specify a production system. They do not report a completed implementation or passing external tests.

**Start with [the roadmap](legacy-roadmap.md) and [the first 12 work packages](legacy-work-packages.md).** The first delivery should let an independent reviewer follow one exported function from exact source and emitted bytes to a checked Lean theorem, then deliberately break one link and see verification fail.

## Executive assessment

Leaner already has a useful [pure compiler](../README.md), [binary64 model](../docs/numbers.md) and [worked proofs](../examples/). The highest priority is establishing what the proof applies to. A true theorem about an incorrect translation can survive both compilation and a theorem audit. A byte-for-byte regeneration check can reproduce that error indefinitely.

The recommended design keeps Rust as the compiler driver, captures the real TypeScript build, specifies JavaScript behavior independently in Lean and checks evidence for each translation. Proof authors use readable pure definitions where their correspondence is proved. Stateful and asynchronous programs have explicit semantics for effects, exceptions, interactions and divergence.

There are three different deliverables.

1. **Product correctness** asks whether the generated Lean program preserves the observed behavior of the identified executable. The stronger TS-source claim also requires validating the compiler's erasure and transformations against independent rules.
2. **Application correctness** asks whether a specific property follows under explicit inputs and assumptions. Example properties include exact quota consumption, absence of a particular exception and cleanup on all permitted paths.
3. **Deployment assurance** asks whether the artifacts, runtime, environment and boundary conditions that justified the property match the actual release.

Make each conclusion visible independently. A production release for a restricted, clearly named profile is possible before the language is complete. Full coverage remains a separate obligation with an auditable denominator. Unrestricted automatic proof of all properties, all future language versions and every possible external system cannot be promised.

## Document map

| Specification | Read it to decide |
|---|---|
| [01 · Scope and contract](01-scope.md) | What exists, what full support means, what users observe and which guarantees can be claimed |
| [02 · TypeScript](02-typescript.md) | How to handle projects, types, configuration, compiler upgrades, JS emit and independent source correspondence |
| [03 · Compiler](03-compiler.md) | Which artifacts cross each boundary, how lowering works and how to reproduce or diagnose a translation |
| [04 · ECMAScript runtime](04-ecmascript-runtime.md) | How to model values, control, state, built-ins, dynamic code, weak references and shared memory |
| [05 · Modules and hosts](05-modules-and-hosts.md) | Which code loads, when it runs, which schedules are legal and what Node, Bun or web assumptions remain |
| [06 · Proofs](06-proofs.md) | Which theorem transfers a property, which dependencies are trusted and how to check evidence independently |
| [07 · External suites](07-external-suites.md) | Where to obtain upstream fixtures, how to adapt them and how to count what actually ran in Lean |
| [08 · Qualification](08-qualification.md) | How to test real applications, set budgets, isolate workers, sign a release, reproduce it and withdraw bad evidence |
| [09 · Roadmap](legacy-roadmap.md) | Which milestones depend on which, who owns them and what evidence unlocks the next stage |
| [10 · First work packages](legacy-work-packages.md) | What the first engineers should change, which files are involved and what a reviewer must see |
| [11 · Research and risks](11-research-and-risks.md) | What prior work offers, where it falls short and which experiments could change the design |

## Requirements index and delivery ownership

The eight specifications define **110 numbered requirements**. The index maps each family to its first or principal milestones. Many rows require continuing work across the lifecycle. Each requirement's acceptance cases are the starting points for individual implementation tickets. A numeric range includes both endpoints.

| IDs | Required outcome | Principal milestones |
|---|---|---|
| [SC-01–05](01-scope.md) | Bound the target, inventory the full surface, define claims and reject gaps honestly | M0, M12 |
| [SC-06–09](01-scope.md) | Specify interactions, behavior relation, uncertainty and evidence level | M0, M2, M5, M8, M10 |
| [SC-10–11](01-scope.md) | Preserve workflows, traceability and continued assurance | M0–M3, every release |
| [TS-01–06](02-typescript.md) | Pin tools, snapshot projects, resolve both graphs and preserve diagnostics | M1, M4 |
| [TS-07–11](02-typescript.md) | Preserve syntax and type facts, capture emit, bind source and deployment | M1–M2, M4, M11 |
| [TS-12–17](02-typescript.md) | Modules, enums, namespaces, classes, decorators, JSX and helpers | M3–M8, M11 |
| [TS-18–20](02-typescript.md) | Close option matrices, incremental checks and version upgrades | M4, M6, M12 |
| [CP-01–04](03-compiler.md) | Product path, canonical artifacts, snapshots and JS validation | M0–M2, M10 |
| [CP-05–08](03-compiler.md) | Effectful core, lowering, refinement and Lean generation | M2–M8 |
| [CP-09–10](03-compiler.md) | Stable identities, cache invalidation, diagnostics and atomic operations | M1, M3–M4 |
| [RT-01–04](04-ecmascript-runtime.md) | Clause register, transitions, completions and identity | M0, M2, M5 |
| [RT-05–09](04-ecmascript-runtime.md) | Numbers, BigInt, UTF-16, conversion and expressions | M1–M3, M5, M7 |
| [RT-10–15](04-ecmascript-runtime.md) | Environments, statements, heap, functions, arrays and iteration | M2–M5, M7 |
| [RT-16–19](04-ecmascript-runtime.md) | Classes, proxies, realms, generators and asynchronous calls | M6–M8 |
| [RT-20–25](04-ecmascript-runtime.md) | Intrinsics, collections, text, regex, JSON, dates, locale and binary data | M7–M8 |
| [RT-26–30](04-ecmascript-runtime.md) | Dynamic code, legacy rules, weak liveness, shared memory and edition closure | M10, M12 |
| [MH-01–04](05-modules-and-hosts.md) | Loading, linking, evaluation, CommonJS and async imports | M1, M4, M6, M8 |
| [MH-05–06](05-modules-and-hosts.md) | Promises, jobs and host scheduling | M8–M9 |
| [MH-07–10](05-modules-and-hosts.md) | External protocols, host packs, agents and observable traces | M5, M8–M10 |
| [PF-01–05](06-proofs.md) | Precise claims, simulation direction, state relation and validation | M0, M2–M5, M11 |
| [PF-06–09](06-proofs.md) | Reusable lemmas, contracts, proof audits and decision reports | M0, M2 onward |
| [SU-01–05](07-external-suites.md) | Test provenance, coverage accounting, TypeScript and Test262 harnesses | M0–M1, M4–M5 |
| [SU-06–07](07-external-suites.md) | Direct numeric checks and semantic witnesses | M1, M3, M5–M10 |
| [SU-08–11](07-external-suites.md) | Node, Bun, web and Unicode cases, replay and upgrades | M6–M12 |
| [QA-01–04](08-qualification.md) | Differential evidence, generated cases, mutation and application pilots | M0–M3, M5, M9 |
| [QA-05–09](08-qualification.md) | Scale, isolation, CI, promotion, operations and revocation | M0, M3 and every release |

## Suggested first decision

Fund M0–M2 and review the evidence before forecasting full coverage. The fastest way to learn whether this design scales is to validate the first byte-to-Lean translation, repeat it for a bigint branch, and measure independent checking and review costs. In parallel, begin the [133 numeric observations](07-external-suites.md) derived from Test262 and the existing VS Code fixture. They exercise the current runtime before general JS support exists.

The milestones, staffing, budgets and proposed paths are design recommendations. There is no delivery commitment, measured throughput or claim that current tests passed. External links identify upstream evidence for research and future qualification. Pin live documentation and tool versions when turning each requirement into a release record.
