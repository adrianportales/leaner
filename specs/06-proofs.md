# 06 · Proof architecture, soundness and application verification

**Central requirement.** A proof author should be able to start from an exported TypeScript operation, read the exact proposition Lean checked, and identify each remaining reason it might fail in production. The toughest failure is a true theorem about the wrong program.

## PF-01 · State the claim independently of the compiler

A claim is a versioned, reviewer-controlled specification stored separately from generated files. It fixes the source anchor, revision, exported binding or whole-program entry, initialization and call protocol, all input quantifiers, preconditions, observation relation, host capabilities, permitted nondeterminism, termination mode, permitted effects, successful and exceptional postconditions and relevant resource assumptions. Give every premise an ID and responsible party. Preserve its exact elaborated meaning as well as reader-facing text.

| Claim | Sufficient evidence | What stays open |
|---|---|---|
| Generated theorem | Reviewed proposition about the actual generated definitions, checked in Lean | Whether those definitions correspond to an input program |
| Formal tree translation | Preservation between an independently defined formal JS tree and generated Lean under declared observations | Tree construction and its relation to actual bytes |
| JS artifact translation | Above plus checked byte decoding, parsing, static semantics, module graph and artifact linkage | Fidelity of formal specification, actual engine and host, TS producer |
| Project behavior | JS artifact result for the exact outputs of an identified build with independently verified provenance | Source-language design intent and correctness of the producer relative to it |
| TS source preservation | Above plus independent TS interpretation, validated source facts and correspondence of erasure and transformations | External specification, deployment, host and other explicitly named assumptions |
| Deployment applicability | Artifact and environment identity, validated boundary conditions and satisfied contracts for the stated claim | Conditions explicitly designated as external, including hardware and engine correctness unless separately established |

A weaker anchor can still support a useful conditional theorem. A new property, stronger anchor, or changed assumptions require fresh evidence. Never promote a label by running more tests alone.

## PF-02 · Define preservation in the right direction

Fix the profile, input relation, initial states and admissible environments. Let **S** denote all behaviors of the selected source semantics and **L** all behaviors of the Lean representation, projected to the same observation domain. Compare matching environments and record all assumptions about coupling their choices. Treat infinite traces, infinite silent execution, abrupt completion, quiescence, termination and observable prefixes explicitly. Every well-formed initial configuration must have a behavior or a justified environmental wait.

| Required relation | Valid conclusion | Counterexample to a stronger claim |
|---|---|---|
| S ⊆ L | A universal safety property proven for all modeled traces transfers to the source if the observation preserves that property. | The model allows an extra throw. A counterexample in Lean may be spurious. |
| L ⊆ S | Each modeled behavior is allowed by the source. Useful for justifying an executable implementation or a witness. | The implementation always chooses the safe schedule. Its safety says nothing about another legal source schedule. |
| S = L | Observational equivalence under the named relation and assumptions. Required for exact translation claims. | Equality of returned numbers alone cannot establish equivalence of effects or termination. |
| Equality up to a finite bound | Evidence only within that bound and its counting convention. | A bug may require one more event or loop iteration. |

For an ordinary deterministic pure function, prove that every related call initializes as specified, terminates normally and returns the related value of the actual Lean definition, with no prohibited visible changes. Include the converse for exactness over matched inputs. Do not quantify over impossible JS arrays as if every Lean list were realizable.

For stateful code, use a simulation relating configurations at observable boundaries. Prove initial correspondence, step matching in each required direction, final-state matching and preservation of allowed waits. Match internal steps with a well-founded stuttering argument or another progress-sensitive proof so an infinite silent loop cannot be erased. Finite-prefix inclusion suffices for appropriate safety properties. Liveness and termination need maximal-run arguments and explicit fairness. Relational claims about two runs need a proof over pairs with the stated coupling. For open code, quantify over admissible caller continuations and callback behavior or state a closed-harness limitation.

## PF-03 · Define relations that can survive real calls

- A world relates realm, environment, object, symbol, buffer and external handle identities. A consistent partial bijection for observable fresh objects preserves both aliasing and separation. Extend on allocation. Forget unreachable state only when the profile justifies it, including weak references, finalizers and retained callbacks.
- Relate object contents and future behavior through internal operations. Preserve prototypes, keys, descriptors, mutability and private brands. Closures may capture cyclic state. Use induction on a finite observation depth or a coinductive relation for repeated calls, then prove the unbounded result where claimed.
- Express allowed mutations using ownership and frame predicates. Include state changes before a throw. Reestablish invariants at every externally visible call, callback, await and return. An unknown callback can invalidate earlier narrowing and heap facts.
- Keep value abstraction explicit. Example restrictions include immutable values with unobserved sharing, well-formed string decoding and a list view of a bounded dense array with standard iterator. If caller behavior could observe a returned reference as fresh, a pure data-only relation is insufficient.
- Distinguish deployable guards, proved reachability facts and trusted caller promises. Running a validator on a proxy may invoke arbitrary code. Specify and verify that validation protocol, or take the boundary as a named assumption. An opt-in wrapper defines a new program until its effects are justified.

## PF-04 · Separate independent semantics from execution

Maintain four Lean layers with explicit dependency direction. A statement about one layer cannot justify its own correspondence.

1. **Reference.** A syntax-directed transition relation on the independently checked source tree with named rules tied to [the pinned edition](https://262.ecma-international.org/16.0/). Define primitives mathematically where possible. Review text-to-rule fidelity, including negative and underspecified cases.
2. **Core.** A smaller instruction machine with a well-formedness predicate and transition semantics. Prove each lowering rule by matching its steps to the reference. A shared primitive is one specification assumption or proof obligation, never independent corroboration.
3. **Execution.** A total bounded runner over explicit machine state and choice streams. Prove a returned answer has a derivation, every finite derivation can be reproduced with sufficient budget and suitable choices, and larger budgets preserve an already finished deterministic result. A stopped run yields only a verified prefix and residual state. Prove resume consistency. No totality theorem follows from choosing a large budget.
4. **Views.** Generate readable definitions and lemmas for functions with established refinement conditions. Prove their relation to the machine. The default exact numeric view is [JS.Number](../Leaner/Runtime/Number.lean). Leave general programs as first-class Lean program data with a semantics, step lemmas and specifications even where a pure view is impossible.

Use structural or well-founded recursion in definitions that must reduce in the kernel, and quantified execution relations for unrestricted loops, recursion and services. [Lean 4.19 recursive definitions](https://lean-lang.org/doc/reference/4.19.0/Definitions/Recursive-Definitions/) explain the limitations of ordinary partial definitions for logical reasoning. Avoid equating opaque partial functions with a source nontermination model.

## PF-05 · Check each translation

Adopt per-compilation [translation validation](https://llvm.org/pubs/2008-11-PASTE-CompilerValidation.html). An untrusted producer proposes decisions and witnesses. Prove once in Lean that acceptance by the checker implies the specific preservation statement for its actual inputs. Also measure which valid programs the checker rejects. Universal correctness of the entire compiler implementation would be a separate theorem.

| Link | Evidence and independent check | Must detect |
|---|---|---|
| Project to emitted bundle | Locked build, actual emitted bytes, runtime resolution and provenance. Add [TS-10](02-typescript.md) for independent source semantics. | Stale build, changed export, altered helper, erased side effect, wrong decorator mode |
| Bytes to SourceTree | Validate complete lexical and grammar derivation, context, scopes, literal conversion, early errors and goals. Tie the theorem to the actual byte sequence, with hashes used for indexing. | Altered newline, changed literal, forged tree, undeclared code in another module |
| Tree to CoreProgram | Rule per construct with child witnesses, binder map, environments, normal and abrupt edges, effects, progress and independent premise proofs | Swapped getter order, captured local, missing cleanup, dropped dynamic load |
| Core to optimized form | Per-pass relation and proven side conditions composed with earlier links | Changed rounding, implicit pure assumption or unproved loop bound |
| Program to generated Lean | Reflect or compare the actual elaborated term with the validated representation and bind it in the preservation theorem | Proof about a second copy of the IR while the user imports a different body |
| Definitions to claim | Compare actual theorem and relevant definitions to an independently elaborated challenge with the same trusted dependencies | Added false premise, changed quantifier, weakened property or proof of an unused lookalike |

Witnesses contain rule and version, source and result references, ordered child IDs, scope and renaming information, dependencies, side conditions, derivation data, claim direction and observation context. The checker reconstructs rule conclusions and verifies the whole root graph, arity, coverage, reachability, termination of checking, permitted imports, absence of circular justifications and exact binding of premises. Use explicit induction or coinduction for cycles. Never accept an assertion solely because a producer marked it proven.

For efficiency, validate a DAG of local theorems and compose across module interfaces. Check interactions when modules share state. A module interface includes effects, initialization, alias and callback behavior in addition to export types. Reuse only proofs with identical dependencies or a checked transport theorem.

## PF-06 · Discharge semantic debts in dependency order

| Family | Required reusable lemmas | First property to transfer |
|---|---|---|
| Binding and values | Alpha-renaming, substitution or environment lookup, freshness, literal representation, lexical lifetime, evaluation order | Boolean negation under shadowing and a chosen receiver |
| Pure control | Conditional branch selection, joins, early return, assignment threading, call substitution, termination and stack discipline | Exact bigint grant policy, including zero and negative requests |
| Binary64 | Decode and representable set, nearest ties-to-even, gradual underflow, overflow, exception/sign table, conversion, comparison, per-operator refinement, bitwise widths | Existing [Numbers](../examples/NumberProofs.lean) results and [signed conversion case](../examples/vscode/VSCodeProofs.lean) for the exact compiled artifact |
| Records, lists and loops | Data projection, fresh allocation abstraction, iterator-to-list correspondence, fold invariant, unchanged inputs and array length domain | Exact quota consumption and no over-allocation |
| Heap and calls | Frame, read/write, alias partition, abrupt update, closure cell, descriptor and prototype rules, dispatch and reentry | Two references observe the same increment, a disjoint object is unchanged |
| Exceptions, generators and effects | Completion precedence, cleanup, resumption, linear use of suspended continuations and trace composition | A resource closes exactly once on specified returns and throws |
| Modules and jobs | Graph instantiation, live cells, scheduling order, all permitted host responses and cache invariants | A cyclic import and an asynchronous cleanup case from [MH-10](05-modules-and-hosts.md) |
| Dynamic, shared and weak state | Parser soundness at runtime, allowed memory executions, liveness and observable nondeterminism | Direct eval sees the correct lexical cell. A forbidden atomic outcome is impossible under the pinned memory rules. |

For numbers, relate the existing integer algorithm to an independently stated mathematical nearest-representable specification. Include both zeros and invalid operations. Evaluate [FloatSpec](https://github.com/Beneficial-AI-Foundation/FloatSpec) or another formal library only after checking definitions, toolchain, axiom closure, licensing, proof completeness and exact treatment of exceptional cases. [Lean's primitive floating-point interface](https://lean-lang.org/doc/reference/4.19.0/Basic-Types/Floating-Point-Numbers/) alone does not supply the required correspondence. The optional integer abstraction needs proof of domain, intermediate bounds, rounding irrelevance and zero-sign irrelevance for the observations. A suitable regression is the existing failure of safe inputs to guarantee safe intermediates.

## PF-07 · Make program verification usable

Provide a contract layer separate from generated code. Support preconditions, success and exceptional outcomes, allowed writes and events, invariants, loop variants, recursion measures, per-suspension obligations, assumed protocols, relational properties and termination mode. Specify a small, typed vocabulary with a documented interpretation in Lean. Permit richer user-authored Lean theorems in reviewed proof modules. Interpret inline annotations as untrusted data.

- Produce verification conditions for each control edge. Track predecessor facts and state versions. Split exceptions, aliasing and possible callbacks. At loops require entry, invariant preservation, exit sufficiency and a decreasing well-founded measure for totality. For mutual recursion, give a measure over the call group or an explicit partial-correctness claim.
- Start automation with definitional computation, simplification, finite cases, arithmetic and existing lemmas. Mark undecided goals open. External solvers can suggest witnesses and proofs. Only independently reconstructed kernel-checked evidence closes a certified goal.
- Provide stable goal identifiers, source spans, minimal dependencies, hypotheses, failing step, counterexample if validated, elapsed resources and suggested missing facts. Preserve manual proofs separately on regeneration. Expose changes to premises even when the theorem name is unchanged.
- Require a non-vacuity review. Show a satisfying input or reachability witness for intended preconditions and representative branches, or explain and independently prove why the region is unreachable. Flag contradictory premises, trivial postconditions, model assumptions equivalent to the goal and partial-correctness proofs used as totality. General satisfiability is undecidable. Unresolved conditions stay visible.
- For counterexamples, require a valid source input, related initial state and admissible schedule. Replay against the matching source or supply a source derivation. Classify an overapproximation-only trace as a candidate.

### Worked verification brief for the quota example

[The current theorem](../examples/Proofs.lean) bounds the result. A stronger requirement for [the actual function](../examples/Quota.ts) says that, with nonnegative available budget and a finite ordinary dense list of plain requests, the result equals the smaller of that budget and the sum of **positive enabled** amounts. Additionally it returns normally, leaves the observed requests unchanged and emits no external effects.

1. Establish the runtime input relation, module initialization, ordinary iteration and absence of reentrant reads. Verify every numeric quantity here is a bigint.
2. Prove the helper returns zero on a nonpositive operand and otherwise the smaller operand. Prove the fold corresponds to all iterator steps, including the empty input.
3. Maintain after each prefix that the used amount is the smaller of the original budget and the enabled positive prefix sum. The remaining suffix length decreases. Verify a disabled or negative request contributes zero.
4. Connect the generated definition and its helper to the exact source anchor. Check the stronger theorem, derive the existing bound, and independently replay both. Replacing the allocator with constant zero must break the stronger theorem on a budget of 2 and a single enabled request of 1.
5. Total consumption alone does not establish who received funds. If the product requires per-recipient fairness or order, extend the specified observations and program interface or give an explicit internal step property. Do not infer either from the sum.

## PF-08 · Minimize and publish the trusted base

| Boundary | Release requirement |
|---|---|
| Human interpretation | Two-person review of normative rule, observations, property, package identity, assumptions and sharp counterexample. Publish known model gaps. |
| TS compiler, loader and parser | Record which mappings are independently checked. Identify every trusted adapter. No silent promotion across a trusted gap. |
| Lean | Pin kernel, library, imports and checker build. Recheck exported declarations in a clean trusted environment. Treat a parser, elaborator or build tool that controls the proposition as trusted until independent comparison is established. |
| Axioms | Enumerate every claim root and transitive dependency, including runtime lemmas and checker soundness. Permit only the reviewed subset of `propext`, `Classical.choice` and `Quot.sound`. Forbid admissions, sorry axioms, unapproved postulates and native proof shortcuts. Record environmental premises in the proposition. |
| Execution | Separate theorem checking from evaluation by compiler, native code, FFI or external service. Qualify optimized and compiled runners independently. Never turn a reference host answer into a proof by trusting the host. |
| Deployment | Record digest algorithm, signer, builder, packaging, environment, validated boundary protocol and residual risks. Digests identify artifacts under integrity assumptions. They do not prove semantic equality. |

Extend the [existing audit](../test/audit-proofs.mjs) from selected names to a machine-checked claim inventory. Reject an omitted root even if every reported theorem passed. [Lean 4.19's axiom documentation](https://lean-lang.org/doc/reference/4.19.0/Axioms/) explains the additional compiler trust behind native decisions. Use the [Lean comparator design](https://github.com/leanprover/comparator) and [validation guidance](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) to evaluate isolated statement comparison and replay. Qualify a compatible revision or build an equivalent check for the pinned toolchain. Do not assume newer tooling works on 4.19. A second kernel is independent assurance only to the extent that its importer, axioms and declaration checks are independent.

## PF-09 · Proof report and gate

For every requested claim publish its original statement, elaborated identity, anchor and observation policy, direction, scope of quantification, dependencies, assumption disposition, certificates, transitive axioms, limits, replay result and deployment match. Each premise is proved, enforced by a verified boundary, explicitly external or unresolved. An external premise permits a **conditional** conclusion only. An unresolved premise blocks the requested certification.

A release must reject a changed body, weakened statement, swapped source bytes, malformed certificate, missing module, new axiom, false result supplied by a mock evaluator, changed toolchain, circular dependency, canceled proof worker and mismatched deployed binary in independent tests. Keep the last known valid proof for its own artifact. Never reuse it for the new one.

### Example decision for the existing VS Code fixture

This is a proposed review exercise using the [upstream identity and observations documented in this workspace](../examples/vscode/README.md). It illustrates how to read a claim. No new execution is reported.

| Question | Required report |
|---|---|
| What function is being discussed? | The exported conversion named `toUint32` at the recorded source revision, with the original const enum, JS binary64 numeric mode and one ordinary number argument. |
| What is the intended proposition? | The result is negative exactly on the closed input interval from 2,147,483,648 through 4,294,967,295. Quantify over all modeled numbers, including exceptional ones. Do not infer behavior from the function name. |
| Which existing evidence is relevant? | The [Lean theorem](../examples/vscode/VSCodeProofs.lean), [generated definitions](../examples/vscode/VSCodeUInt.lean) and [differential fixture](../test/vscode.test.mjs). Require fresh reproduction for the selected build. |
| What would elevate this to an artifact theorem? | Check the exact compiler emit, inlined constants, branch direction, numeric comparison, signed bitwise conversion, module initialization, source-to-core and core-to-definition links. Prove the property transfers under the declared input relation. |
| What else would elevate it to a source theorem? | Independently validate the source parse, binding, enum evaluation and erasure, including the relevant TypeScript options, against the output. |
| What would defeat it? | A changed upper-bound comparison, unsigned substitution or wrong enum version can change the endpoint result. At 4,294,967,295 the recorded conversion returns −1. A stale claim must fail even if another set of sampled inputs agrees. |
| What does it say about an installed editor? | Nothing about reachability or impact in a particular editor build until its executable closure, call sites, inputs and host assumptions are independently established. |
