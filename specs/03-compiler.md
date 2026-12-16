# 03 · Compiler architecture and artifact contracts

Read [scope](01-scope.md) and [TypeScript requirements](02-typescript.md) first. The interfaces below are proposed data contracts. Paths described as new are planning targets. No implementation accompanies this specification.

## Architecture decision

Use one verified semantic path. Start with captured output, decode it into an independently specified JS tree, then compile to a small effectful language in Lean. Keep the current readable pure definitions as a second representation proven equivalent when possible. Users can prove properties over either representation. This avoids having to represent every JS object as a Lean structure or expanding all proof goals into a large interpreter.

**CP-01 · Maintain one production compiler.** Keep [the Rust entry point](../src/lib.rs) for project orchestration, structural lowering, packaging and resource control, a replaceable compiler-specific adapter for TS, and Lean for the reference relation, executable semantics and certificate checker. This reuses existing passes without duplicating TS type checking. Costs include multiple toolchains, data marshalling and a Node dependency for 5.9.3. Keep the driver outside the trusted proof checker.

- Freeze single-file compatibility fixtures before migrating each pass. Keep a ledger of intentional differences, including fixes for any demonstrated semantic defects.
- Compare Rust CLI, Rust library and Node-driven fixtures on results, normalized diagnostics, exit behavior and failed publication. Locate the checker and runtime in a clean install outside this workspace with no access to the build directory.
- Retain the synchronous single-file library and CLI with explicit versioning for API changes. Do not switch the default pipeline until there are zero unexplained differences and all downstream proof projects replay.
- Keep pure-mode byte compatibility until a declared format change. Version new files independently. Exclude stale build products from the test and release paths.

## Data flow and invariants

| Stage and proposed owner | Consumes | Produces | Limit the claim or reject when |
|---|---|---|---|
| 1. Snapshot, `src/project/` | Roots, build selector, profile, entry, policy, read-only file view | ProjectSnapshot and request digest | Untracked read, alias collision or unresolved configuration |
| 2. Version adapter, initially [typescript.cjs](../src/typescript.cjs) extended behind a versioned interface | Snapshot | FrontendFacts, EmitBundle, diagnostics, complete resolution trace | Unavailable version, omitted output or unrepresented transformation |
| 3. Load planning, `src/link/` | Emitted bytes, package metadata, host profile | LoadPlan including unresolved dynamic sites and external contracts | Required load has no code, rule or contract |
| 4. JS validation, `src/js/` and `Leaner/Source/` | Byte slices, parse goals, environment and grammar version | SourceTree with static semantics and optional derivation witness | Invalid syntax, early error, unsupported row, mismatched tokens |
| 5. Elaboration, `src/core/` | SourceTree, LoadPlan | CoreProgram, source map, rule applications, dependency graph | Dangling binder, ill-formed edge, unsupported effect |
| 6. Refinement, [pure IR](../src/ir.rs) plus `src/refine/` | CoreProgram, entry contracts | Optional PureView and side conditions | Absence of proof prevents promotion of that view |
| 7. Emission, [emitter](../src/emit.rs) and `src/evidence/` | Canonical artifacts and selected views | Generated Lean files, manifest, certificate inputs, proof obligations | Identifier collision, encoding or size failure |
| 8. Independent check, `Leaner/Check/` and verifier driver | Actual generated terms, source anchor, signed-off claims, rule library | Kernel theorems, dependencies, proof report | Any missing link, unapproved assumption or changed statement |
| 9. Publication, CLI and CI | Sealed artifact set and release policy | Immutable bundle and separate signed attestation | Missing requested evidence, partial output, changed inputs or publication race |

Stages 3 and 4 iterate together. Starting from each entry, validate the actual emitted unit, enumerate its requests including synthetic helpers, resolve each under its loader, and visit new units until the graph closes or records a dynamic boundary. Complete graph-level linking after static validation. Preserve observable failures and their order separately from discovery order. Ordinary compile ends at emission and atomic publication of a clearly labeled translation. A certification request must include stage 8 before publication. A release request additionally requires deployment checks. The program never runs during compilation. Execution belongs in an isolated qualification harness.

### CP-02 · Canonical transport

Use a versioned, length-delimited envelope for each artifact and tool request. Include schema family and major/minor version, producer build, request identity, declared byte length, content digest, dependency digests and payload. Use one documented canonical byte representation per schema with cross-language golden vectors. For the first revision use UTF-8 JSON with sorted ASCII field names, no whitespace outside strings, arrays in specified order, necessary escapes only, no duplicate keys, explicit tags and no implicit defaults. Encode opaque bytes and binary64 bits as fixed-order lowercase hexadecimal, integers as canonical decimal strings, arbitrary JS strings as sequences of four-hex-digit UTF-16 units. Distinguish missing, empty, null, undefined and holes. Hash original files as raw bytes, never as reserialized syntax.

Reject unknown semantic fields or variants, duplicate IDs, overflows, invalid lengths, trailing input, cycles in tree-only fields, malformed ranges and unsupported schema versions before traversal. Bound allocations, depth, decompression and diagnostics. A failed worker or truncated reply cannot produce an empty valid module. Exercise independent Rust, TS and Lean decoders where used. Round-trip lone surrogates, subnormals, noncanonical NaNs in byte arrays, negative zero, huge integers and graph cycles.

### CP-03 · Snapshot and emit bundle

- **ProjectSnapshot** includes logical file ID, original content, digest, encoding, canonical path under a logical root, module kind, case and symlink policy, configuration chain, compiler and library identities, package lock, file existence probes including misses, project edges, environment allowlist and entry selection. Preserve path effects observable by JS separately from reproducible build paths.
- **FrontendFacts** includes per-file syntax and symbol identities, declarations and merges, checked signatures, diagnostics and suppression inventory, erased versus emitted classification, transformation decisions and origin records. Treat types as proof hints unless independently justified.
- **EmitBundle** stores exact runtime bytes and their file order, maps, declarations, helper references, export mappings, package assets and build provenance. A post-transform application supplies a new bundle. Never substitute independently regenerated bytes unless identical.
- **LoadPlan** contains resolved canonical module keys, dependency kind, conditions and attributes, required host capabilities, dynamic-load policy, runtime path bindings, initialization roots and external contracts. Preserve edge order and cycles. The module graph is data. It is distinct from the acyclic Lean import graph.

**Acceptance.** Change a transitive declaration, package export condition, previously missing file, helper version or working-directory alias. Invalidate affected evidence even when generated text happens to match. Moving a checkout with the same logical inputs preserves semantic artifacts unless runtime paths actually change.

### CP-04 · JS source anchor

Specify an independent grammar, tokenization relation, static semantics and tree in Lean, organized by [ECMA-262 grammar conventions](https://262.ecma-international.org/16.0/#sec-grammar-summary) and clauses 10–16. Keep the lossless parse witness distinct from desugared operations.

1. Decode bytes according to the host, record BOM and hashbang treatment, retain raw slices and line terminators including comments. Track byte and UTF-16 positions. Runtime strings passed to dynamic parsing start as code units.
2. Determine Script, Module, function body, direct eval or other appropriate goal and context. Check lexical goals for division versus regex, templates and escapes. Preserve automatic semicolon insertion, line restrictions, directive prologues and parenthesization where meaningful.
3. Resolve cover grammars, destructuring and arrow parameters, private names, contextual yield and await, labels, strictness, duplicate declarations and module early errors. Represent syntax, early, linking and runtime errors separately.
4. Record literal spellings, cooked and raw template values, exact numeric conversion, original function text, scope declarations, environment accesses and all child order. No recovery tree may anchor a theorem.
5. Start with an explicitly trusted parser and independent comparison. Progress to a Lean checker that validates token coverage, productions, unambiguous choices, source decoding and static side conditions against the exact bytes. A successful parse witness proves acceptance for that input. Completeness and correct rejection require additional evidence.

**Adversarial cases.** Alter a token while preserving tree shape, swap a line terminator after return, change an escaped identifier into a keyword, confuse a regex with division, or parse a module as a script. The next stronger claim must fail on each stale witness. A TS parser accepting JS extensions is insufficient.

### CP-05 · CoreProgram

Use a closed set of operations with typed **internal** sorts. Distinguish language values, references, property keys, bindings, environment and object identities, completion records, iterators, continuations, jobs, byte sequences and host requests. Preserve dynamic language tags. No slot classified as a reference is read as its value without the corresponding operation.

| Component | Required structure | Independent well-formedness check |
|---|---|---|
| Unit | Module/script ID, goal, strictness, declaration tables, imports, exports, function bodies and literal pool | Unique IDs, valid source references, correct initialization and binding kinds |
| Function | Call/construct kind, formal parameter plan, receiver mode, scope chain, captured cells, home object, private environment, entry block | Parameters, captures and special bindings agree with lexical rules |
| Block | Ordered instructions, typed block arguments, normal and abrupt successors, source origins | Definitions dominate uses, arities and sorts agree, each reachable path ends in an explicit transfer |
| Effect | Abstract operation ID, ordered operands, state input/output, possible abrupt completion, observable host action or suspension | No dropped intermediate state, unhandled throw or duplicated evaluation. Distinct normal and abrupt flows. |
| Transfer | Branch, jump, call/return, throw, unwind, break/continue, yield/await, job resume or halt | Label scope, handler nesting, pending completion, activation and resumption rules hold |
| Correspondence | Rule and version, source nodes, generated instructions, premises, side goals, observation policy | Every source operation justified, including legally erased ones. No orphan target behavior. |

State threading may be explicit or enforced by the operational semantics. Specify exactly one order for effectful instructions. Retain explicit continuations for exceptions, resumption and tail calls. Keep large standard algorithms as named, versioned Lean operations with independently checked rules. Avoid expanding the full runtime into each generated module.

### CP-06 · Lowering review cases

| Source behavior | Required lowering | Failure a test must reveal |
|---|---|---|
| Compound property update with effectful base, key, getter, right side and setter | Evaluate the base and key expressions once, hold the reference, perform each required key conversion at its specified point, read, compute and write with the original receiver | Repeated key, double getter, changed receiver or setter after a throw |
| Optional call on a method | Preserve the base when required, check the correct nullish site, evaluate arguments only on the live path | Lost receiver, evaluating skipped increment, treating zero as absent |
| Return through nested cleanup | Save the pending completion, unwind the right frames, apply specified precedence for replacement | Earlier return overrides throwing cleanup or closes iterator twice |
| Loop captures | Allocate per-iteration lexical cells where required, retain shared cells otherwise | All closures observe the final iteration or a shared variable stops updating |
| Destructuring default with iterator | Get the iterator once, default only on undefined, perform required close on exit | Null replaced, source reread or wrong throw wins |
| Class field referencing a previous field | Preserve constructor, super, initialization, brand, decorator and static order from actual emit | Assignment substituted for definition invokes an inherited setter |
| Module cycle | Instantiate live cells before evaluation, preserve relative effects and uninitialized reads | Topological sort masks a temporal dead zone |
| Decimal and arithmetic sequence | Associate every rounding with its specific source operation | Algebraic reassociation changes the existing maximum-safe-integer example |

### CP-07 · Refinement and optimization

Keep an unoptimized CoreProgram for replay. Implement optional transformations individually. Each transformation declares its domain, preserved observation policy, witnesses for discharged premises and cost bound. Block common-subexpression elimination across user conversion, proxy traps, mutable reads or reentry without a proof. Never infer purity from a TS type. No fast-math assumptions in the exact profile.

For the pure view, infer candidates for existing scalar, record, list, let, conditional, join, direct call and fold forms. Prove initialization, totality, evaluation order, boundary predicates, unchanged observable heap, absent hidden calls, stable built-ins and permitted identity abstraction. Every use of a narrowed numeric domain needs a proof for all operations on the taken path. If proof fails, retain the checked general representation when allowed and explain the missing optimization. If the user demanded that view or a property depending on it, fail that request.

### CP-08 · Lean output and proof stability

- Generate a bundle namespace from a validated user prefix and collision-resistant module identities. Make internal naming injective across encoding, Unicode, case folding, generated names, Lean keywords, helper names and imports. Use independent private symbols and readable exported aliases. Detect collision in the actual consuming project.
- Emit closed Lean data and definitions from a whitelist of constructors, imports and names. Treat source text and user annotations as data. No splicing tactics or comments. Attach source text needed for evaluation as encoded data.
- Partition strongly connected module groups into data tables with symbolic addresses and separate proof units. Emit shared continuation blocks once. Bound generated nesting, split large constants and preserve deterministic declaration order.
- Separate semantic definitions, optional views, correspondence theorems, exported contracts and user proofs. User files survive regeneration. Provide a migration map for changed exports, premise changes and removed theorems. Validate generated terms against the agreed IR in the kernel, including the actual type and body used downstream.
- Acceptance includes a cycle across two files, a pathological chain of independent conditionals, colliding user and Lean names, and a one-line implementation edit that preserves the public contract. Rebuild and check affected dependent proofs.

### CP-09 · Identity, source maps and incremental checking

Map many-to-many relations through source, checker facts, emitted spans, JS nodes, instructions, Lean declarations, theorem goals and runtime events. Record reasons for synthetic origins and uncertainty. Distinguish a stable logical symbol ID from its revision digest. Report UTF-16 columns and one-based lines to match [the current API](../README.md), with independent byte ranges and logical filenames. Test CRLF, BOM, supplementary characters and inserted helpers.

A cache entry depends on raw and negative input facts, effective options, resolution graph, profiles, policies, operation versions, transitive interfaces and every reachable executable body for translation and deployment, including opaque definitions, certificates, toolchain, external contracts and relevant environment. Use immutable content-addressed nodes and an atomic root for each completed generation. On mismatch or corruption rebuild. Validate cached evidence like fresh evidence. If invalidation cannot be proven precise, rebuild the full closure. Compare clean and incrementally rebuilt manifests over edit sequences, including rollbacks and races.

### CP-10 · Public contract and failure atomicity

Expose inventory, translate, freshness, elaborate, certify, check-property, explain, replay and qualify as distinct operations. Operations accept a snapshot or explicit roots, profile, entry set, evidence policy, output location and resource budget, returning a versioned report and artifact references. Retain legacy `--check`, `--verify`, `--json`, numeric modes, stdin, stdout and exit codes for existing uses. New operations follow exit 0 for requested evidence obtained, 1 for semantic, proof or freshness failure and 2 for usage, tool, I/O or infrastructure failure. Include structured status for inconclusive limits. Never map unknown to success on a proof request.

Each diagnostic identifies phase, stable code, severity, primary and secondary spans, importer path, affected profile/claim, missing rule or assumption, suggested next action and replay key. Keep the old JSON array for existing callers. Fail closed on unsupported schema, invalid UTF-8 file input, stale certificate, non-file output, input alias, timeout and cancellation. Stage writes outside the source tree or under an explicitly designated output root. Protect against symlink and hard-link aliases, verify the snapshot has not changed, publish a complete immutable bundle via a single atomic pointer update, then release staging. Readers must observe either complete version. An old valid artifact cannot satisfy a failed new request.

## ArtifactManifest and evidence lifecycle

The manifest is the review entry point across CP-02–10. The first work packages use these names for the logical records. Large fields may live in separately hashed immutable objects.

| Required group | Contents | Validation rule |
|---|---|---|
| Request | Schema, operation, entry bindings, profile and claim IDs, target assurance, toolchain and policy digests | Independently compare with the request. A producer cannot silently omit a requested export. |
| Materials | Snapshot, actual emit, executable closure, external contracts, trusted modules, effective options, resolution facts and environment | Recompute each referenced digest and verify the expected origin. Classify every runtime edge. |
| Semantic outputs | Grammar and semantics versions, source tree, core program, Lean declarations, view identities, transformation and dependency graph | Tie each output to its immediate inputs, ordered rule applications and exact downstream import identity. |
| Provenance | Span maps, synthetic origins, declaration identities and diagnostics | Report missing spans and ambiguous origins. They cannot determine proof success. |
| Obligations | Required roots, statements, anchor, direction, assumptions, evidence requirements, applicability and owner | Check completeness against the separately controlled claim inventory. |
| Evidence | Per-root decisions, witness references, proof dependencies, supported rows, test reports and resource limits | Verify artifact identity at each boundary. Distinguish advisory results from mandatory ones. |
| Publication | Content root, deployment subjects, permitted host settings, support window and revocation reference | Bind a separate attestation to the final root. Exclude a record's own hash and signature from its hash input. |

Use immutable snapshots for successive stages. A translation root commits to the request, materials, semantic outputs, provenance and obligations. A proof report refers to that root. A release root commits to the translation root, proof and qualification reports and deployment subjects. Keep signatures and mutable revocation status outside these roots. This avoids circular identities and allows verification without recompiling. Independent regeneration remains a separate freshness check.

Every obligation has one disposition. **Pending** has no decision. **Passed** satisfies the exact stated check. **Failed** has contradictory evidence. **Blocked** has an unmet dependency or unsupported rule. **Inconclusive** includes exhausted resources. **Out of scope** requires a predeclared justification. A requirement that was applicable at request time cannot be removed by the producer. A change creates a new root with fresh decisions. Preserve prior decisions for audit and consult current revocation status before accepting any old root.
