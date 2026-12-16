# 02 · TypeScript projects, emit and source correspondence

**The front end must answer three separate questions.** Which program did TypeScript check? Which JavaScript files will the loader execute? Which facts about the source survive into a proof? A project can pass the first check and fail to resolve a module at runtime. A declaration can promise a number while its implementation returns a string. Record the evidence for each answer separately.

The initial contract uses the output of the pinned TypeScript 5.9.3 compiler and the [2025 edition of ECMA-262](https://262.ecma-international.org/16.0/) with an explicit host. This choice makes a reproducible TypeScript interpretation available immediately. A theorem about the captured executable still depends on its link to the source, its interpretation by the JavaScript model and its deployment. Even perfect agreement with `tsc` would reproduce bugs in that version of `tsc`.

## Where this starts

The [Rust checker](../src/check.rs) and [TypeScript adapter](../src/typescript.cjs) check one virtual ES2022 input as a module, with five selected library files, resolution and emit disabled. The adapter transmits selected syntax children and symbol numbers. The [Rust lowerer](../src/module.rs) handles declarations, dependencies and enum constants. The [current contract](../docs/semantics.md) relies on caller-supplied values and excludes most effects.

Preserve this as a regression baseline. Use one versioned compiler adapter called by the Rust driver for project mode. Compare overlapping semantics with single-file mode. A successful legacy translation alone cannot satisfy the project requirements below.

## Project acquisition and checks

### TS-01 · Pin the interpretation

Identify the compiler package by version **and content**, compiler host executable, standard libraries, adapter build and protocol, effective options, invocation mode, project roots, target language edition, entry points, loader conditions, platform and any transform or helper package. Keep the TypeScript emit target separate from the edition of JavaScript that executes the result. For example, ES5 output may still call newer built-ins. Use only the selected compiler installation, even if the input workspace contains another copy.

Start with an explicit ES2022 target, ESNext modules, strict checks and a closed project of local modules with explicit runtime extensions. Select and record the resolver, initially TypeScript's bundler resolution for this fixture profile, with **no bundler transformations**. Apply a second actual runtime resolution check under TS-06. Keep the isolated single-file mode separate. Expand the option matrix through TS-12–20.

**Acceptance.** Changing only the compiler bytes, default library, loader conditions or target invalidates the corresponding evidence. A wrong compiler version fails before translation. Replaying a captured project requires no mutable registry lookup.

### TS-02 · Construct a sealed input snapshot

Capture exact input bytes, encoding, project-relative identities, relevant directory listings, file existence and failed lookup results, symlinks and real paths, case rules, package metadata, dependencies, lockfiles and all configuration ancestors. Include generated inputs by content with producer provenance. Acquire file data once, resolve against that immutable view and reject ambiguous paths, invalid decoding or a changed file during capture. Specify supported encodings per profile, starting with UTF-8 with or without BOM. Hash bytes before decoding.

Allow reads only inside recorded roots. Treat unapproved filesystem access as a distinct denial, never as evidence that a module is absent. Disable automatic dependency installation, lifecycle scripts, plugins, ambient compiler injection, network lookup and project-controlled loaders in the translation process. A workspace symlink to a dependency outside the approved roots needs a separately captured dependency root.

**Acceptance.** Moving an equivalent virtual tree preserves logical identities. A change in observable emitted paths produces distinct execution evidence. Test two case-colliding paths, symlink aliases, a missing file created between builds and an undeclared global type package in an ancestor directory.

### TS-03 · Interpret configuration with the pinned compiler

Use compiler configuration parsing and host APIs for JSON with comments, inherited configs including arrays of bases, package-based inheritance, relative path origins, substitutions, command-line overrides, root discovery, globs and default options. Record raw and resolved options, implicit defaults and their origin. Relative paths in inherited configuration follow the declaring file's location. [TypeScript configuration inheritance](https://www.typescriptlang.org/tsconfig/extends.html)

Inventory every compiler option for this version. Classify it by its effects on file selection, diagnostics, resolution, emit, declaration surfaces, provenance, output paths or performance. Require an explicit disposition for unsupported, deprecated and unknown options. Preserve the actual project settings. A stricter analysis pass may run separately and must leave the target artifact unchanged.

**Acceptance.** Compare effective config, ordered root set and diagnostics with the same compiler's command-line invocation. Exercise an inherited output directory, a child overriding includes, a file excluded from root discovery but imported by a root, and circular inheritance. Explicit file lists and project invocations must remain distinct.

### TS-04 · Build the full project graph

Track project references, composite builds, declaration output and maps, generated declaration consumption, global scripts, triple-slash references, library overrides, `types`, `typeRoots`, ambient packages, augmentations, mixed JS/TS with JSDoc, JSON and declaration files including module-specific extensions. Use the pinned solution builder for build mode. Reproduce project order and diagnostics. Keep cyclic project references distinct from valid module cycles. Record precisely which declaration file a consumer read and bind it to the producer snapshot. [Project references](https://www.typescriptlang.org/docs/handbook/project-references.html)

**Acceptance.** A three-project solution with a shared dependency must agree with a clean reference build. Invalidate consumers when an exported type or inlined enum changes. Invalidate execution evidence when a dependency's implementation changes behind identical declarations. Detect stale declarations and partial output from a failed dependency. A declaration-only package contributes types and still needs an implementation if loaded at runtime.

### TS-05 · Preserve diagnostics and enforce admission independently

Collect configuration, options, global, syntactic, semantic, declaration and emit diagnostics as applicable for every project. Preserve diagnostic category, code, message chain, related locations, phase, project and optional file/span. Report UTF-16 coordinates using the existing one-based human-facing convention. A global error stays global. Retain the compiler's reported status alongside Leaner's admission decision.

The default checked source profile requires an error-free full check, no diagnostic suppression in claimed source, and complete required emit. Audit `@ts-ignore`, `@ts-expect-error`, `@ts-nocheck`, file check pragmas, `noCheck`, unchecked JS and skipped declaration checking. Record each resulting gap, including trusted library exemptions. A configured project with gaps can supply executable bytes for a separately scoped artifact analysis. It cannot earn the missing source checks. Do not interpret `strict` as proof of type safety.

This admission gate matters because [TypeScript 5.6 changed build behavior](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-6.html) to allow downstream work after upstream errors. Output presence is insufficient.

**Acceptance.** Extend [directive tests](../test/directives.test.mjs) to distinguish real directives from JSX text, regular expressions and template segments, including nested expressions, Unicode separators and astral characters. Include a build that emits despite a type error and one whose requested checks are disabled. Both must fail the checked source gate.

### TS-06 · Resolve twice and reconcile

Maintain distinct graphs for the compiler and loader. Each edge records the originating project and file, source and emitted specifiers if present, kind, import or require context, conditions, relevant package decisions, consulted files, selected identity or failure and the reason for divergence. Type-only edges can disappear. Helpers, JSX runtimes and rewritten imports can introduce new edges.

Cover the pinned compiler's legal resolution combinations including classic and Node legacy modes where supported, Node16, NodeNext and bundler resolution, with the corresponding legal module options. Track extension substitution, package type, package self-reference, `exports`, `imports`, `typesVersions`, custom conditions, workspace links, package identity, `paths`, `baseUrl`, `rootDirs`, module suffixes, arbitrary extensions and shadowed packages. Delegate precedence to the selected compiler. For example, [TypeScript's module reference](https://www.typescriptlang.org/docs/handbook/modules/reference.html) explains why a path alias can resolve in the checker while the emitted bare specifier fails at runtime.

Reconcile runtime imports against the selected loader's actual rules and artifacts. Static resolution may yield a specific modeled load failure. Dynamic requests need an explicit environment, a proved finite set of targets or a declared external contract. A missing model must never be silently converted into a JavaScript exception.

**Acceptance.** Test a dual package whose type declaration, ESM entry and CommonJS entry differ, an alias that checks but fails to load, a missing side-effect import, a symlink giving two module identities under one loader setting, and a changed package export condition with unchanged source.

## Evidence delivered to the translator

### TS-07 · Preserve syntax and binding facts without trusting compiler internals

Expose a versioned, bounded, data-only interface. Source facts include file and project identity, parse goal, declaration status, source span, ordered children, exact token text where significant, binding and declaration references, alias edges, merged declarations, scope and value/type/namespace meaning. Include overload selections, contextual types, narrowing at use sites and resolved constants only as advisory evidence. Derive revision-local IDs from the snapshot and syntax positions with disambiguators. Keep durable public IDs based on the module, exported name and declaration space separately, with a checked mapping to this revision. Avoid compiler memory addresses, traversal-dependent internal IDs and display text as keys.

Cover scripts, modules, TS, TSX, JS, JSX, MTS, CTS, MJS, CJS and corresponding legal declaration inputs. Preserve hashbangs, directive prologues, comments influencing transforms, automatic semicolon insertion boundaries, escaped identifiers, private names, template raw/cooked distinctions, regex lexical goals and ambiguous JSX/generic syntax. Preserve UTF-16 code units and binary64 distinctions across the interface. Record missing or elided nodes explicitly. Reject malformed, dangling, duplicate or out-of-bounds references. Use a finite graph for recursive types and bound expansion.

**Acceptance.** Two shadowed locals, a shorthand field read, an aliased re-export, a merged symbol and a locally shadowed built-in all resolve independently. A computed key containing a lone surrogate round-trips. An unknown syntax kind fails the affected claim with a location. Replay the same project in another process and compare normalized records.

### TS-08 · Define what a TypeScript type can contribute

The [TypeScript handbook acknowledges unsound assignability](https://www.typescriptlang.org/docs/handbook/type-compatibility.html). The general execution model therefore accepts dynamic JavaScript values. Richer Lean views require a proved relation to those values under explicit preconditions. Associate every proposed assumption with its source, scope, invalidation events, discharge method and affected claim. Keep unresolved relations visible. Never insert runtime guards into the artifact to make a theorem easier.

| Family | Required treatment | Counterexample or acceptance test |
| --- | --- | --- |
| Primitives, literal types, widening, unique symbols, branded values | Prove tag, identity and value restrictions where used. A static number range needs arithmetic evidence. | A NaN or signed zero survives a number annotation. Two symbols with equal descriptions stay distinct. |
| Nullability, optional parameters and properties, tuples, rest, indexed access | Distinguish absence, own undefined, inherited values, holes, out-of-bounds reads and explicit argument count. [Exact optional properties](https://www.typescriptlang.org/tsconfig/exactOptionalPropertyTypes.html) | An absent property and a present undefined property differ under membership tests. Default parameter evaluation can run in both calls. |
| Structural records, interfaces, index signatures, arrays, readonly views, recursive types | Relate locations, prototypes, descriptors, extra fields and aliasing. Require a frame or ownership argument before treating state as immutable. | A mutable alias changes a readonly view. A getter mutates another field. A cyclic object cannot become a finite tree without justification. |
| Unions, intersections, discriminants, guards, assertion functions, inferred predicates | Derive refinements from executed checks, preserving exceptional branches and later invalidations. Prove user predicate contracts. | A callback changes a discriminant after narrowing. A predicate returning true for every value supplies no invariant. |
| Generics, constraints, variance, overloads, call and construct signatures, polymorphic receiver | Check each permitted call against the actual implementation, including receiver, effects and callbacks. Preserve one shared runtime implementation unless specialization is proved equivalent. | An overloaded function returns the wrong variant. Two type instantiations share mutable static state. |
| Mapped, conditional, distributive and template literal types, inferred type variables, type queries, utility types, key and indexed operators | Delegate static reduction and inference to the pinned checker. Keep unresolved results symbolic or omit the refined view. | A deeply recursive conditional type hits a checker limit. No fallback to an unrestricted proof premise is permitted. |
| Explicit or implicit `any`, `unknown`, `never`, `void`, casts, non-null and definite assignment assertions, `satisfies`, const assertions | Preserve erased behavior. Require independent evidence for unreachability, initialization, purity, non-nullness or result restrictions. | A void-typed callback returns a value, an asserted non-null read throws, and a supposedly exhaustive switch receives an unexpected value from JS. |
| Ambient declarations, global augmentation, generic library contracts, JSDoc and foreign implementations | Bind executable bodies or state named assumptions about input, return, throw, alias and effect behavior. Account for augmentation effects separately. | Swapping an implementation behind a constant declaration hash invalidates dependent execution claims. |

When narrowing depends on a heap read, track what could change that read across writes, callbacks, accessors, suspension and re-entry. A validator is an ordinary effectful program. Prove its relation to the exact data later consumed, including the possibility of a second read returning a different value.

### TS-09 · Capture the real emit

For 5.9.3 use the [compiler program and emit APIs](https://github.com/microsoft/TypeScript/wiki/Using-the-Compiler-API), intercepting compiler writes into a private output tree. Use the [pinned program implementation](https://github.com/microsoft/TypeScript/blob/v5.9.3/src/compiler/program.ts) and [transform order](https://github.com/microsoft/TypeScript/blob/v5.9.3/src/compiler/transformer.ts) when resolving version-specific questions. Record write order, output IDs, exact bytes including BOM and line endings, originating files, declarations, maps and skipped outputs. Detect output clashes, attempted input overwrite and incomplete writes. A single-file transpiler cannot serve as the project emit oracle.

Feed exact executable files to a JavaScript parser for the configured goal and edition, with early errors and host wrappers accounted for. Preserve source text needed for reflective operations. Parse the emitted helper code too. Reject a capability gap such as residual JSX before issuing a successful execution claim. Do not repair invalid output. A project configured for no emit or declaration-only output requires separately identified executable artifacts or a separately labeled hypothetical build.

**Acceptance.** For every admitted profile compare the captured executable tree byte-for-byte with a clean invocation of the same compiler and virtual layout. Compare diagnostics and outputs independently. Add a fixture whose cross-file constant inlining differs from isolated transpilation, an output collision and a project with only declarations.

### TS-10 · Carry source correspondence across each stage

Maintain a many-to-many origin ledger from source spans and symbol identities to emitted file ranges, parsed executable nodes, lowered operations and Lean declarations or proof obligations. Classify erased syntax, duplicated code, synthetic helpers, combined outputs, approximations and unknown origins. Preserve source and generated coordinate spaces separately. [ECMA-426](https://tc39.es/ecma426/) specifies zero-based UTF-16 columns for JavaScript maps. Convert explicitly to the diagnostics convention.

Source maps aid navigation. They cannot justify a semantics rule. If maps are disabled, preserve artifact identity and record weaker navigation. Any instrumented auxiliary emit must be isolated from the real artifact. Require correspondence evidence before attributing a theorem to a source function, especially after decorators, re-exports, overloads or replacement of an exported binding.

**Acceptance.** Locate a failure inside a downleveled async helper and return its generated position, originating call sites where known and confidence. Detect a stale or malicious map without executing URLs or reading undeclared paths. A wrong map cannot change the executable semantics or establish a proof.

#### Additional obligations for independent source preservation

To close the stronger [source-level claim](01-scope.md), specify the source constructs in a separate formal model indexed by the compiler policy, including the order of binding, initialization and execution. Write the expected semantics independently of the actual emit. A rule that simply defines a construct to mean whatever the compiler printed would make the test circular. Distinguish reviewed choices where the language admits multiple interpretations from documented compiler behavior and discovered implementation defects.

| Obligation | Evidence required before claiming correspondence |
| --- | --- |
| Original input | Tie source bytes to parsed syntax, binding and resolution facts. Check each fact needed by a lowering rule independently or identify it as a trusted premise. Missing validation leaves a claim starting at the trusted representation. |
| Type erasure | Show that removing a type-only construct preserves evaluation count, order, reference and receiver behavior, lexical bindings and module classification. Erase only the type component of an expression. Recheck decisions where metadata or elision consumes type information. |
| Materialization | Specify an independent expansion or transition rule for each runtime-bearing TS-12–17 construct and option combination. Check freshness of temporary bindings, access to helpers, initialization order, exception paths and resulting imports. |
| Whole-program composition | Link replacements and imports across project boundaries. Match reachable state and interactions including divergence under the declared observations. If reflective access exposes transformed text, model the precise emitted text or restrict the claim with a proved non-observation condition. |
| Static conclusions | A claim that TypeScript's checker always infers the right type requires a separate formal typing judgment and soundness argument for the stated subset. A claim about executing an artifact need only justify the specific type assumptions it uses. |

**First proof case.** Start with an annotated arithmetic function from the pure corpus. Bind its exact declaration, show erasure preserves evaluation of each operand and map the two separately rounded operations to the actual output. Deliberately change one emitted operation while keeping a plausible source map. The proof must fail. Next, qualify a constant enum across files. Choose the intended signed-zero rule explicitly. If a specification preserves a negative zero but the compiler emits positive zero, report a failed source correspondence and retain only the valid artifact result. Repeat this process for every family before extending the source claim. Follow the [proof rules](06-proofs.md) for residual trust and claim direction.

### TS-11 · Bind to the deployed unit

Bind the claim to the entry point, export lookup time, receiver, invocation protocol, complete executable closure, loader configuration and any dynamic dependencies. Validate deployed bytes and module identity independently of source freshness. For bundled or post-processed code, capture the final files and verify them directly or supply checked correspondence across every transform. Capture chunks, manifests, injected globals, externals, assets and runtime bootstrap.

**Acceptance.** A rebuild with a changed helper, minifier, package condition or environment substitution must require rechecking the affected relationship. An export that is replaced at module initialization must be verified through its final binding. Editing only an erased annotation requires fresh source evidence even if an unchanged executable proof can be reused by digest.

## Runtime-bearing TypeScript features

Each family below needs both a compiler comparison and an observable execution case. Start with exact emitted JavaScript. Replace helper algorithms or generated machinery with concise Lean operations only after proving the replacement valid for the recorded version and environment.

| ID | Feature and required behavior | Qualification examples |
| --- | --- | --- |
| TS-12 | Preserve import elision, type-only modifiers, empty imports, re-exports, import assignments, export assignment, dynamic import, import attributes, interop wrappers, relative extension rewrites and module markers. Distinguish synthetically allowed default imports from actual wrapper behavior. See [verbatim module syntax](https://www.typescriptlang.org/tsconfig/verbatimModuleSyntax.html) and [extension rewrites](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-7.html). | A type-only declaration disappears. Under verbatim mode an inline type-only specifier can leave an empty import that still runs initialization. Compare extension rewrites with a package alias that stays unchanged. Check a CommonJS default getter and a live re-export. |
| TS-13 | Preserve numeric, string, heterogeneous, computed, ambient and constant [enums](https://www.typescriptlang.org/docs/handbook/enums.html), reverse mappings, use-site inlining, preservation settings, isolated compilation, merged namespaces, class/function merges and global augmentation. | Retain the [signed-zero inlining case](../test/enum.test.mjs) and [VS Code fixture](../examples/vscode/README.md). Test a computed member with a side effect, repeated numeric values overwriting a reverse mapping, no reverse mapping for a string member, reopened namespaces and two versions of an ambient enum. |
| TS-14 | Distinguish erased access modifiers, abstract and declared members, ECMAScript private fields, accessors, parameter properties, derived constructor order, static blocks and [definition versus assignment of fields](https://www.typescriptlang.org/tsconfig/useDefineForClassFields.html). | Observe inherited setter invocation versus definition of an own property using a dynamically provided prototype. Record order relative to base construction and parameter assignment. A declared-only field adds no initializer. Test private-brand failure and a downlevel helper. |
| TS-15 | Separate legacy experimental decorators and metadata from [standard-style decorators supported since 5.0](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-0.html). Preserve expression evaluation, application sequence, replacement, added initializers, accessor behavior, static initialization, metadata lookup and failure. | Compare logs for stacked decorators and a class replacement. Exercise a throwing initializer and legacy parameter metadata with and without the expected reflection library. Require diagnostics for incompatible decorator flags. |
| TS-16 | Cover [JSX modes](https://www.typescriptlang.org/docs/handbook/jsx.html), per-file pragmas, classic factory and fragment names, automatic production and development imports, spread order, keys, children, whitespace, entities and intrinsic versus component names. Preserve and React Native modes require a further transform whenever JSX remains. | Record factory identity, arguments and import effects for nested fragments with getter-bearing spreads and an explicit key. Preserve development-mode path information when observable. Do not infer a rendering theorem from a factory-call theorem. |
| TS-17 | Preserve actual lowering of lexical captures, destructuring, default/rest parameters, computed keys, object and array spread, tagged templates, optional calls, nullish and logical assignments, iteration, generators, asynchronous code and resource management. Bind inline, external or global [helpers](https://www.typescriptlang.org/tsconfig/importHelpers.html) and polyfills by content. | Compare [iteration modes](https://www.typescriptlang.org/tsconfig/downlevelIteration.html) on an astral character with a working iterator and on a holey array. Check single getter evaluation, preserved method receiver, iterator closing on abrupt exit, awaited disposal in reverse order and the [nested error when disposal also fails](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-2.html). A missing helper must remain an explicit dependency or modeled failure. |

### TS-18 · Close the profile matrix

Inventory every legal target and module kind from the pinned compiler, including older supported targets, ES modules, CommonJS, Node-specific variants, preserved modules, scripts, AMD, UMD, System and concatenated outputs where legal. Add combinations in order of observed demand. A loader-dependent format requires a matching loader contract before execution support. Keep separate rows for emitted grammar, compiler checks, loader support and proof coverage. Unsupported combinations need a reason and a test. Parser acceptance alone cannot promote a row.

Track proposals and preserved syntax independently. [TypeScript 5.9 preserves deferred imports](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-5-9.html) in certain module modes. Require a matching language or extension model before executing them. Distinguish the TypeScript compiler from native type stripping, Bun, Babel, SWC, esbuild, custom transforms and framework pipelines. For example, [Node's native type stripping](https://nodejs.org/api/typescript.html) ignores project configuration. Each producer requires its own pin and artifact evidence.

**Acceptance.** For each enabled profile, exercise every enabled syntax family and option value, all legal pairs of interacting options and fixed high-risk combinations. Include target × field mode × decorators, module mode × package type × interop, JSX mode × import source × module resolution, and iteration × helper policy × available globals. Pairwise coverage aids selection and leaves higher-order interactions to explicit cases. A pinned project using a different transpiler cannot reuse a `tsc` claim by filename.

## Reproducibility and exit conditions

### TS-19 · Test clean, incremental and compatibility paths

Key analysis by the entire relevant snapshot, including unsuccessful probes, declarations, compiler version, option defaults and graph edges. Separate caches for checked source, executable semantics and proof artifacts. A compiler build-info file is a performance input with no independent evidentiary value. Compare warm and cold builds after additions, deletions, renames, configuration edits, failed builds, branch changes and interrupted writes. Require equal diagnostics, graph choices, executable bytes and source links for equivalent inputs. Preserve meaningful order in all comparisons.

**Acceptance.** Retain the existing examples and failure corpus in compatibility mode. Compare the Rust library, CLI, new project driver, saved regression fixtures and independent pinned compiler outputs for the facts they share. Investigate discrepancies against the relevant oracle. Run the TypeScript compiler suite against the front-end contract and runtime suites against executable behavior as specified in [external qualification](07-external-suites.md).

### TS-20 · Qualify upgrades without carrying forward unsupported claims

Maintain a release ledger indexed by exact compiler, language edition, configuration family and host. Each row names the syntax and option inventory, evidence owner, upstream fixture IDs, positive and negative cases, expected diagnostics, emitted digests, runtime observations, remaining assumptions and support decision. For each update, diff parser kinds, options and defaults, library surfaces, resolution, transforms, helpers and diagnostics. Run the previous corpus under both pins. Every changed outcome requires classification, a new expected result with rationale or a block on promotion.

Required follow-on work includes [TypeScript 6.0 defaults and deprecations](https://www.typescriptlang.org/docs/handbook/release-notes/typescript-6-0.html), the [TypeScript 7 native compiler](https://devblogs.microsoft.com/typescript/announcing-typescript-7-0/) and the [2026 ECMAScript edition](https://262.ecma-international.org/17.0/). Qualify the dimensions independently. The 7.0 release did not ship the previous programmatic API. Pin native binaries, platform and checker parallelism, develop a separately validated adapter, and compare clean-build results under fixed worker settings. Until the required native facts are available, limit the CLI capture path to the evidence it actually produces. Do not use an older checker to certify newer source behavior.

**Completion test.** Reconstruct the project from the recorded inputs in a clean environment, verify all declared type-check and emit outcomes, reconcile every execution edge, recover the exact artifact and independently locate the claimed source and runtime binding. Any unresolved item limits the published claim. A declaration of complete support for a version requires closing its whole inventory, including currently deferred families.
