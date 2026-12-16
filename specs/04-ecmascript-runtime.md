# 04 · ECMAScript semantics and the Lean runtime

**Decision.** Give the JavaScript emitted by the selected TypeScript build an explicit operational semantics in Lean. Generate convenient pure definitions when their correspondence to that semantics can be established. The runtime is an object of proof in its own right. Correct code generation on top of an incorrect addition, property lookup or job rule can certify the wrong result.

The first language baseline is [ECMA-262, 16th edition, June 2025](https://262.ecma-international.org/16.0/). An ES2022 TypeScript emit target can execute against this baseline. The emit target, available declarations, language edition and deployed engine are separate choices. Record all four. Deal with later editions under RT-30. See [TypeScript](02-typescript.md), [compiler](03-compiler.md), [modules and hosts](05-modules-and-hosts.md) and [proofs](06-proofs.md) for the adjoining contracts.

The existing [semantic contract](../docs/semantics.md) is a useful restricted case. Its result-only relation deliberately forgets allocation, aliases and effects. Even a function taking an apparently immutable record can trigger a getter, and a zero-argument function can allocate a fresh object on each call. Generalizing the syntax without changing that relation would invalidate client proofs.

## 1. Foundation

### RT-01 · Inventory the semantic surface

Maintain a versioned register keyed by edition, stable clause anchor and production alternative, abstract operation or intrinsic member. Include static semantics, early errors, runtime algorithms, internal methods, tables, initialization, negative constraints, and dependencies reached indirectly. A single row for “Array supported” is inadequate. For each row record the following.

- Applicability by profile, including strictness, script or module, legacy, normative optional, host and implementation choices.
- Inputs, order of observable steps, possible reentry into user code, writes, exceptions, suspension points and referenced rules.
- Source rule, Lean realization, correspondence theorem or explicit assumption, owner, regressions, external suite identifiers and outstanding gaps.
- Status for modeling, execution, proof and qualification separately. A successful test changes only the tested status. A support claim needs the transitive dependency closure at its advertised assurance level.

Build the inventory against [conformance §2](https://262.ecma-international.org/16.0/#sec-conformance) and the normative clauses. Audit manually against the edition, including prose outside machine-extractable algorithms. [ESMeta](https://es-meta.github.io/) offers a second way to extract operations and investigate divergences. Check its supported revision and manual patches before comparing. It is an independent engineering check, with no automatic proof credit.

**Acceptance.** Drop the species constructor dependency from an array-producing method. The coverage check must identify the incomplete method even if basic array tests pass. Report missing and surplus entries when the specification snapshot changes.

### RT-02 · Specify a machine with observable transitions

Define a declarative small-step relation over the validated SourceTree and separate transition rules for CoreProgram. The source rules inspect syntax and the target rules inspect instructions. Both may use the same independently reviewed language primitives. Any shared primitive is a common assumption until its specification correspondence is established. Prove the lowering relation across the two machines and verify the bounded interpreter against the machine it runs. Use explicit continuations so infinite source recursion, exceptions, callbacks and suspension never rely on Lean's call stack for their meaning. The [JSCert and JSRef work](https://doi.org/10.1145/2578855.2535876) provides precedent for separating a mechanized specification from an interpreter. Its era and language coverage require a fresh comparison with this edition.

| Boundary | Required information | Invariant |
| --- | --- | --- |
| Input | Program digest, parse goals, retained source, entry, profile, initial realm, arguments, environment and host assumptions | Each reference has the expected sort and a live target. Root aliases agree with the caller relation. |
| Agent | Context stack, active expression or instruction, continuations, lexical, variable and private environments, active script or module, realm, kept objects | Nested calls and resumed contexts restore the correct realm, strictness and caller state. |
| Shared state | Object, environment, symbol, module, byte storage and job tables, counters and host state | Allocation is fresh. Corresponding references may have different concrete addresses across runs. |
| Step | Internal step, observable event or typed request with matching resumption | Side effects up to an abrupt exit persist. No implicit native fallbacks. |
| Evidence | Ordered observations, terminal result or pending state, relevant reachable heap, choices and rule identifiers | Internal diagnostics can be erased without changing behavior. Public observations remain available to client proofs. |

Keep the public trace projection distinct from debug traces of internal steps. Preserve all interactions visible to the modeled caller, including callback order, host requests and changes to accessible aliases. Preserve latent behavior of returned functions and promises under future calls and resumptions. A post-state snapshot alone cannot establish contextual equivalence. Define admissible observations and contexts for each claim.

**Acceptance.** Prove preservation of state well-formedness and progress into a transition, a legitimate wait, or a final state for each admitted fragment. For fixed permitted choices, prove determinism up to fresh naming where applicable. Prove a completed bounded run follows the relation and a finite execution can be replayed with sufficient budget and the same choices. Distinguish a proved infinite internal loop, a quiescent pending promise, an unsupported host interaction and an exhausted runner. The runner need not decide divergence.

### RT-03 · Carry completions through every rule

Use [specification records in §6](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html) for normal, throw, return, break and continue completions, with an optional value and label where permitted. Preserve the internal empty marker, a missing argument and the language value `undefined` separately. Model references, iterators, descriptors and other internal results without leaking them as ordinary JavaScript values.

Handle suspension with a resumable continuation. Distinguish finite completion, ongoing execution including divergence, and quiescent or blocked systems. Resource limits of the verification runner, malformed evidence and unmodeled cases are tool outcomes. They cannot be caught by a JavaScript handler. A deployed engine limit that can throw needs its own modeled rule or a reported resource precondition.

**Acceptance.** Returning through a normal finally block preserves the return. A throwing finally replaces it. Throwing a primitive preserves that precise primitive. A setter that mutates state and throws leaves the mutation visible after the catch. Budget exhaustion inside a try block never invokes the catch block.

### RT-04 · Distinguish values, identities and specifications

Represent undefined, null, booleans, Number, BigInt, UTF-16 strings, symbols and objects according to [language types §6.1](https://262.ecma-international.org/16.0/#sec-ecmascript-language-types). Objects include callable and constructable variants. Use separate internal markers for absence, empty outcomes, holes and uninitialized bindings. Property keys are strings or symbols. Private names have fresh identity and their own namespace.

Use an injective, extensible correspondence between reachable reference identities, preserving cycles, brands, descriptors, closures, prototypes, shared backing stores and observably distinct values. Preserve registered, unique and well-known symbol identities across the appropriate realms. Collection or compaction requires a proof that future observations survive renaming, including weak observations where enabled.

**Acceptance.** Two equal-looking objects compare unequal. A cyclic object and its alias compare equal. Equal symbol descriptions do not imply identity. Repeated lookup of a registered key shares identity. Reading an absent property and an own undefined property may agree while own-key tests differ. Round-trip the graph without calling getters or application serialization hooks.

## 2. Primitive operations and expression evaluation

### RT-05 · Complete binary64 semantics

Start with [Binary64](../Leaner/Runtime/Binary64.lean), [Arithmetic](../Leaner/Runtime/Arithmetic.lean), [Bitwise](../Leaner/Runtime/Bitwise.lean) and [existing proof coverage](../docs/numbers.md). Preserve the transparent integer-based implementation as a candidate realization. Prove these operations against a second, mathematical interpretation of [Number operations §6.1.6](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-number-type). Define the representable set, nearest representable neighbors, halfway parity, overflow boundary, signs and exceptional results independently of the implementation's search and division routines.

1. Cover decoding and encoding, literals from emitted text, decimal and radix parsing and printing, signs of zero, subnormals, infinities and NaN. Include halfway and very long strings. Record specification-permitted choices.
2. Prove addition, subtraction, multiplication, division and truncated-quotient remainder, including every exceptional pair. Round once per specified operation. Prohibit reassociation and fused operations without a refinement argument.
3. Cover equality, order, unary conversions, shifts including unsigned right shift, bitwise truncation, exponentiation and numeric intrinsics. Isolate implementation-approximated cases under RT-20. Keep raw byte observations under RT-25.
4. Require proof of all path-specific intermediate range, integrality, signed zero and observation conditions before a mathematical integer shortcut can transfer a property. A TypeScript annotation or safe input alone cannot discharge them.

**Acceptance.** Half of the least positive subnormal rounds to positive zero. Its negative counterpart yields negative zero. The reciprocal distinguishes the zeros. At the maximum safe integer, adding two then subtracting the original returns one. An exact negative multiple leaves a negative zero remainder for a nonzero finite divisor. Exercise carry into infinity and crossing from subnormal to normal. Compare bits for determinate results and test the separate NaN policies.

### RT-06 · Complete BigInt semantics

Map BigInt values to unbounded mathematical integers, with explicit [BigInt rules](https://tc39.es/ecma262/2025/multipage/ecmascript-data-types-and-values.html#sec-ecmascript-language-types-bigint-type) for division toward zero, remainder, exponentiation, infinite two's-complement bit operations, signed shifts including negative counts, radix conversion and width restrictions. Preserve distinct explicit conversions, arithmetic mixing errors and allowed mixed comparisons.

**Acceptance.** Negative seven divided by three yields negative two with remainder negative one. Zero divisor and negative exponent raise RangeError. Unary plus on a BigInt, unsigned right shift and mixed Number and BigInt multiplication raise TypeError. Compare a BigInt just above 2⁵³ to a rounded Number without first rounding both. Check sign extension and narrowing to zero bits.

### RT-07 · Carry all UTF-16 code units

Use sequences of 16-bit units with the language length limit of 2⁵³ − 1. Preserve unpaired surrogates across parsing, transport, hashing, comparison, concatenation, indexing, slicing, property names, output and witnesses. The [current adapter](../src/typescript.cjs) marks ill-formed text and the pure contract assumes well-formed input. Both boundaries must change before admitting these values. Retain scalar-string shortcuts only for operations with a proved relation. Distinguish code-unit order and indexing, code-point traversal and user-perceived text. See [String type](https://262.ecma-international.org/16.0/#sec-ecmascript-language-types-string-type) and [text processing](https://tc39.es/ecma262/2025/multipage/text-processing.html).

**Acceptance.** A supplementary character has length two and iterates once. A slice can yield an isolated surrogate that survives serialization unchanged. Concatenating matching halves creates a pair. Canonically equivalent strings can compare unequal. Order a supplementary character against U+E000 by units, then verify the different scalar ordering would fail.

### RT-08 · Centralize conversions and comparisons

Give each [abstract operation in §7](https://tc39.es/ecma262/2025/multipage/abstract-operations.html) its own observable contract. Include primitive conversion with hints, boxing, truthiness, numeric and string conversions, property keys, lengths, indices, clamping, callable and constructor checks, strict and loose equality, SameValue, SameValueZero and relational comparison. Preserve conversion order even for reversed comparisons. Conversion can read properties, call user functions, suspend via host reentry or throw. Invalidate assumptions about mutable state after callbacks.

**Acceptance.** A custom primitive conversion runs once at the required point and can redirect addition to concatenation. If it throws, later conversions disappear. Empty numeric text converts to zero while partial numeric text distinguishes conversion from prefix parsing. NaN fails strict self-equality yet matches a Map key. The zeros agree under strict equality and differ under SameValue. Explicit string conversion of a symbol succeeds where implicit concatenation throws.

### RT-09 · Evaluate references and expressions in source order

Preserve the base, unresolved name or unevaluated key conversion, strictness and receiver of each reference until the relevant read, write, delete or call. Cover primary expressions, literals, spreads, templates including raw and cooked forms, calls and construction, all unary and binary operators, short circuits, optional chains, conditionals, updates, simple, compound and logical assignment, destructuring and comma expressions. Preserve reference loss through value-producing operators. Apply [expression rules §13](https://tc39.es/ecma262/2025/multipage/ecmascript-language-expressions.html) even if the static type makes a branch appear impossible.

**Acceptance.** For a simple computed write on an ordinary object, evaluate the key expression first, evaluate the right side, then convert the key for the write. Contrast a read-modify-write that needs a key for the first read. A nullish optional chain skips its computed index. Logical operators return selected operands. A getter followed by a failing right operand never calls the setter. Repeated evaluation of one tagged template site reuses its template object within its realm.

## 3. Bindings, mutation and control

The following requirements follow [execution contexts §9](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html), [object behavior §10](https://tc39.es/ecma262/2025/multipage/ordinary-and-exotic-objects-behaviours.html), [statements §14](https://tc39.es/ecma262/2025/multipage/ecmascript-language-statements-and-declarations.html) and [functions and classes §15](https://tc39.es/ecma262/2025/multipage/ecmascript-language-functions-and-classes.html). Build RT-10 through RT-13 together in small slices. A lexical reference can precede heap support. A user-defined accessor needs the call machinery.

| ID | Requirement | Minimum discriminating cases |
| --- | --- | --- |
| RT-10 | Model declarative, function, global, module and object environments, private environments, mutable and immutable cells, hoisting, declaration instantiation, per-iteration bindings, temporal dead zones and live imports. Preserve global lexical and global object distinctions. | An early var read yields undefined. A lexical read before initialization raises ReferenceError even under typeof, while typeof on an unresolvable identifier succeeds. Loop closures over distinct let cells retain distinct values. A later write is visible through a captured cell. |
| RT-11 | Model statement lists, blocks, if, switch, fallthrough, all loops, labels, break, continue, return, throw, catch binding, finally, debugger host policy and empty statement values. Include update of empty completions. | A labeled continue exits nested control through cleanup once. A matching case can bypass the default before it. A throwing catch binding still runs finally. An infinite loop cannot establish a total return claim. |
| RT-12 | Implement ordinary internal methods, prototype traversal, descriptor validation, accessors, extensibility, enumeration order, integrity levels, deletion, receiver-aware writes, literal definitions and object rest and spread. Keep own property creation distinct from assignment. | An inherited setter receives the original receiver. Copying an enumerable accessor by spread reads it once into a data property. A failed strict write throws. [Array indices](https://262.ecma-international.org/16.0/#sec-ordinaryownpropertykeys) precede other strings and symbols in ordinary own-key order. A key of 4,294,967,295 stays among non-index strings. Delete and reinsert changes non-index creation order. |
| RT-13 | Give functions code, saved environment, realm, this mode, constructability, home object where applicable and observable metadata. Model declarations, expressions, arrows, methods, bound functions, call, apply, construction, new target, default and rest parameters, mapped and unmapped arguments, recursion and specified tail positions. | A detached strict method loses its receiver. An arrow keeps lexical this and cannot be constructed. A simple non-strict parameter can alias arguments, a defaulted parameter cannot. An omitted argument and an explicit undefined both trigger a default yet have different argument counts. Reentrant recursion restores the caller. |
| RT-14 | Implement array exotic definitions, holes, inherited indices, length constraints, truncation, sparse updates, iteration, species, callbacks, copying and mutating methods, stable sort with consistent comparators and specified freedoms otherwise. Track the exact length read and presence check per algorithm. | A hole skips a map callback on a clean prototype yet yields undefined in ordinary array iteration. A prototype property changes that result. Index 4,294,967,295 is an ordinary property. Truncation past a nonconfigurable index deletes higher entries before failure, then restores length to that index plus one. |
| RT-15 | Preserve iterator records, next method acquisition, result validation, exhaustion, iterator helpers, close rules, array and object binding patterns, omitted elements, rest, defaults, for-of and the separate for-in enumeration rules. Include asynchronous closing through RT-19. | Early break invokes an available return method once. A same-loop continue does not close. A throw from the body wins over a throw while closing. A close error can replace a normal early exit. Destructuring one value closes a still-open iterator. |

Review each [indexed collection method](https://tc39.es/ecma262/2025/multipage/indexed-collections.html) separately. For example, converting the existing list fold to a general for-of proof needs a stable iterator lookup, absence of holes and interfering writes, and correspondence between each successive iterator step and one list element. A read-only type provides none of these guarantees on its own.

## 4. Objects that carry behavior

### RT-16 · Classes and private state

Implement class definition evaluation, heritage, computed names, constructor and prototype linkage, methods, getters and setters, static blocks, field initialization and private environment capture. Preserve source-specified ordering among name evaluation, method installation and initialization. Distinguish base and derived construction, constructor return rules, uninitialized this, super lookup using the home object, the actual receiver and new target. Treat each class evaluation as a fresh source of private names. For downleveled classes execute the emitted helper and property operations, including differences between definition and assignment. See [class definitions](https://tc39.es/ecma262/2025/multipage/ecmascript-language-functions-and-classes.html#sec-class-definitions).

**Acceptance.** A derived field initializer observes state set by the base constructor. A native public field bypasses an inherited setter that an assignment-based transform could invoke. A class call without construction fails. Two evaluations of one class expression have incompatible private brands. A proxy wrapping a branded target does not automatically acquire its private slots.

### RT-17 · Exotic objects, Proxy and Reflect

Inventory every internal method of each exotic object. Include bound functions, strings, arguments, arrays, integer-indexed views, module namespaces, immutable prototypes and proxies. Route indirect operations through that dispatch. Implement [Reflect and Proxy](https://tc39.es/ecma262/2025/multipage/reflection.html) with optional trap lookup, target fallback, receiver forwarding, callability, revocation and invariant checks against the target state at the specified time. Trap lookup and trap execution can both reenter.

**Acceptance.** A proxy reporting a different value for a nonconfigurable, nonwritable own data property raises TypeError. Duplicate own keys fail. An omitted trap forwards the receiver. A revoked proxy fails on access. Reflecting an unsuccessful ordinary write can yield false where a strict assignment throws. No proxy handler executes during passive witness encoding.

### RT-18 · Realms, intrinsics and observable source

Bootstrap a coherent intrinsic object graph for each realm. Include constructor and prototype back-links, global object and global this, property attributes, callable metadata, shared symbols and a per-realm template registry. Model built-in identity even when globals are shadowed or replaced. Distinguish the realm associated with a called function, its caller and the constructor supplying an instance's default prototype. Preserve exact emitted function source where available, and model the host source-availability rule and native-function rendering alternatives per [fundamental objects §20](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html). Source maps cannot reconstruct text discarded by transformations.

**Acceptance.** An ordinary array created in one realm passes a different realm's array brand test but can fail that realm's instanceof check. Replacing a global function changes a later dynamic lookup while a saved reference retains its behavior. A cross-realm error carries the appropriate prototype. Function source inspection preserves emitted comments and spacing where the source is available.

### RT-19 · Generators, promises and async execution

Use [control abstractions §27](https://tc39.es/ecma262/2025/multipage/control-abstraction-objects.html) to define generator state and transitions, yield delegation, next, return, throw, async generators, asynchronous iterators and adaptation from synchronous ones. Keep pending abrupt completions across suspended cleanup. Model promises with distinct settlement, resolution, handled state, reaction lists, capabilities, species, thenable adoption and once-only resolving functions. Cover all static combinators, prototype methods, async function entry and await. Await uses promise jobs even for immediate values.

The language produces job requests containing the callback, realm, captured state and arguments. The [host scheduler](05-modules-and-hosts.md) handles enqueuing, rejection notifications, job selection, checkpoints and host tasks. On resumption, reenter the same machine with the matching normal or abrupt input. Never implement jobs by silently advancing the developer machine's event loop.

**Acceptance.** [Generator parameters](https://262.ecma-international.org/16.0/#sec-runtime-semantics-evaluategeneratorbody) initialize at call time and can throw. The generator body starts on the first next call. The generator rejects reentrancy and can yield from finally during return. Async generator requests are serviced in order. A thenable getter can run synchronously while invocation is queued. A second resolution loses. Self-resolution rejects. An awaited rejection reaches the correct catch. A synchronous callback to Promise.try runs before its reactions. An empty race may stay pending. Compare event order and final values.

## 5. Library coverage

### RT-20 · Define every intrinsic and the allowed variability

Use the full inventories in [global object §19](https://tc39.es/ecma262/2025/multipage/global-object.html), [fundamental objects §20](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html) and [numbers and dates §21](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html), plus RT-14 through RT-19 and RT-21 through RT-29. Record member identity, initialization order, name, length, descriptors, receiver checks, genericity, argument defaults, coercions, exception branches and overrides. Include indirect intrinsics without global names, primitive wrappers, native errors, AggregateError, causes, global numeric parsing and URI functions. Build required members incrementally with their first dependents.

Classify each variable result or trace. Preserve the exact mandated cases. Describe allowed alternatives relationally with consistency constraints over the whole execution. For implementation-approximated math, model mandatory exceptional branches exactly, then either quantify over the permitted implementation function or name a pinned implementation with justified error bounds. A conservative overapproximation can support a universal safety result with a coverage proof. It cannot establish exact equivalence or realize a purported counterexample without an admissible witness. A generic epsilon comparison is unsound for branching on a low bit.

**Acceptance.** Verify per-realm descriptor snapshots. A forged wrapper fails a brand check. Malformed URI encoding throws URIError. Rounding negative one half by Math.round yields negative zero. A replacement Math function gets called. A theorem crossing a transcendental threshold exposes its approximation premise. A comparator that can observe sort call order triggers a choice analysis.

### RT-21 · Keyed collections

Cover all [Map, Set, WeakMap and WeakSet operations](https://tc39.es/ecma262/2025/multipage/keyed-collections.html), intrinsic iterator objects, construction from arbitrary iterables, entry access, mutation during traversal, grouping and set-like operands. Implement keyed equality, zero normalization, insertion order, deletion and re-addition, live iterators, constructor cleanup and weakly holdable key checks. Defer weak clearing to RT-28.

**Acceptance.** Two NaN insertions update one key. An iterated negative zero key has positive sign. Deleting and reinserting moves a key to the end. An iterator can see an appended entry while active. Object grouping coerces keys where Map grouping preserves object identity. A registered symbol cannot serve as a weak key while a fresh unregistered symbol can.

### RT-22 · Text operations and regular expressions

Implement [String and RegExp §22](https://tc39.es/ecma262/2025/multipage/text-processing.html) from the same code-unit model. Include splitting, replacement callbacks, dispatch through well-known symbols, case conversion, normalization, code-point handling, padding and locale-sensitive overrides. Record the [Unicode character data](https://www.unicode.org/reports/tr44/) and [normalization rules](https://www.unicode.org/reports/tr15/) used by each profile.

Separate pattern grammar and early errors from matcher behavior and object protocols. Cover all flags, Unicode and Unicode sets modes, inline modifiers, property classes, captures and indices, backreferences, lookarounds, greediness, backtracking priority, named groups, sticky and global matching, lastIndex, replacement syntax, escaping and empty-match advancement. Bound the test runner independently of semantic match failure. Study [Warblre](https://github.com/LindenRegex/Warblre) for a mechanization and edition-difference checklist. Its ECMAScript 2023 Rocq model requires edition reconciliation and proof transfer before any Lean reuse.

**Acceptance.** Compare capture vectors including unmatched groups and offsets in code units. Sticky failure resets lastIndex. Global string matching with an empty pattern advances across a surrogate pair according to Unicode mode. A custom symbol replacement receives the actual arguments. Test an unmatched backreference, a backward assertion, a Unicode set subtraction and a scoped case modifier. A budget cutoff on a long search is inconclusive.

### RT-23 · JSON and structured text

Implement [JSON §25.5](https://tc39.es/ecma262/2025/multipage/structured-data.html#sec-json-object) with its own grammar, duplicate names, number conversion, data properties, reviver traversal, replacers, spacing, own-key ordering, toJSON calls, escaping, omissions and cycle detection. Use it for JSON module parsing where specified. Keep the evidence transport independent so it can express values that JSON loses.

**Acceptance.** A parsed `__proto__` key is an own data property. A reviver can delete an array entry. Serialization of undefined differs between a property and an array element. Negative zero serializes as zero, nonfinite numbers as null, a bare BigInt throws in an unmodified realm, repeated aliases serialize and a cycle throws. A lone surrogate emits an escaped form.

### RT-24 · Dates, clocks and internationalization

Implement time arithmetic, clipping, invalid dates, date-time string grammar, local and UTC construction and conversion, getters, setters, formatting, and declared implementation-specific parse extensions. Source current time, time zone and randomness through explicit environment choices. Record [time zone data](https://www.iana.org/time-zones), default locale, calendars, numbering systems, supported locales and any [CLDR data](https://cldr.unicode.org/) by version and digest.

Where internationalization is provided, inventory the applicable compatible [ECMA-402 edition](https://tc39.es/ecma402/2025/) including inherited changes to core methods, locale negotiation and data-dependent behavior. Validate compatibility on upgrade against [later editions](https://tc39.es/ecma402/2026/). An abstract service can support conditional proofs if its assumed behavior is visible. Full coverage requires closure for that API surface.

**Acceptance.** Include a leap day, invalid date conversion, clipping just beyond 8.64 × 10¹⁵ milliseconds, a local daylight-saving gap and repeated hour, conflicting locale options and an unsupported locale fallback. Replaying the same permitted choices reproduces the result. Updating time zone or locale data invalidates dependent evidence.

### RT-25 · Byte storage and typed arrays

Use byte-addressable backing stores with identity separate from views. Cover [ArrayBuffer, SharedArrayBuffer and DataView](https://tc39.es/ecma262/2025/multipage/structured-data.html) and [all typed array kinds](https://tc39.es/ecma262/2025/multipage/indexed-collections.html), including Float16. Model fixed and tracking lengths, resizing, growth, transfer, detachment, validation after reentry, canonical index strings, byte offsets, overlap, endianness, integer narrowing, clamping, floating conversions and BigInt element rules. Coordinate shared access with RT-29.

The current canonical NaN encoding is adequate for a specific interchange convention. Raw byte copies must retain the original bit patterns. Numeric writes must respect the implementation's allowed, consistent NaN encodings under [NumericToRawBytes](https://tc39.es/ecma262/2025/multipage/structured-data.html#sec-numerictorawbytes). Where a target distinguishes NaN encodings internally, augment the execution relation with the necessary provenance or restrict the claim. Language equality still follows RT-08.

**Acceptance.** Read a big-endian value through an overlapping byte view. Exercise an overlapping copy, tie-to-even byte clamping, half-precision rounding, invalid negative zero string index, a detached view, shrink followed by regrowth and reentrant resize during conversion. A bytewise copy of a noncanonical NaN payload survives unchanged. A numeric round trip is checked under its own policy.

## 6. Requirements for full coverage

### RT-26 · Dynamic compilation and execution

Model direct eval, indirect eval and the ordinary, generator, async and async-generator dynamic function constructors. Follow [eval and host string compilation policy](https://tc39.es/ecma262/2025/multipage/global-object.html#sec-eval-x) and [dynamic function creation](https://tc39.es/ecma262/2025/multipage/fundamental-objects.html#sec-createdynamicfunction). Determine directness from call syntax, reference and intrinsic identity. Preserve strictness, visible bindings, private environments, parameter and body parse goals, declaration instantiation, early errors, realm and completion values. A valid caller can dynamically produce a syntax error.

Represent the runtime parser and validation relation inside the model for arbitrary generated strings. A precomputed finite set is sufficient only under a checked closure proof or an explicit domain restriction. Apply [lexical grammar](https://tc39.es/ecma262/2025/multipage/ecmascript-language-lexical-grammar.html) and static semantics with the correct context. Never execute the string on the translation host. A host policy that forbids dynamic compilation is distinct from a translator missing this feature.

**Acceptance.** Direct eval can read a caller-local value hidden from indirect eval and a dynamic function constructor. A shadowing function named eval behaves as an ordinary call. A non-string eval argument returns unchanged. A computed malformed script raises a catchable SyntaxError at execution. A string derived from external input cannot escape the modeled environment.

### RT-27 · Legacy, optional and host-specific cases

Classify mandatory legacy clauses separately from optional selections using [§2](https://262.ecma-international.org/16.0/#sec-conformance), [Annex B](https://tc39.es/ecma262/2025/multipage/additional-ecmascript-features-for-web-browsers.html) and the forbidden extensions in §17.1. A browser profile must implement the applicable web legacy rules. Other profiles must declare their selections consistently. Cover sloppy scripts, with environments and unscopables, restricted function properties, block function declarations, legacy escapes, HTML-style comments, web RegExp rules and the host object behavior affecting equality, truthiness and typeof. Preserve each parse goal's restrictions.

**Acceptance.** Pair script and module cases for a legacy comment and strict-mode rejection cases for with. In a permitted non-strict script, an unscopable property allows lookup to continue outward. Compare a browser's special legacy HTML object with an ordinary object and verify that the behavior cannot arise by forging an ordinary data property.

### RT-28 · Weak liveness and cleanup

Use [execution and liveness §9.9](https://tc39.es/ecma262/2025/multipage/executable-code-and-execution-contexts.html) and [memory management §26](https://tc39.es/ecma262/2025/multipage/managing-memory.html). Model permitted joint clearing, kept-alive values, weak collections, weak references, finalization cells, held values, unregister tokens and cleanup jobs. Liveness in this standard can depend on hypothetical future observations. A concrete conservative collector only explores some behaviors. For universal claims over all compliant collectors, quantify over admissible clearing or prove a sound overapproximation. Keep the collector's choices separate from the Lean host's garbage collection.

**Acceptance.** A successful dereference keeps its target alive until the prescribed clearing boundary. Two references to one target cannot independently disagree immediately after atomic clearing. Unregistering the token suppresses the corresponding pending cell. A proof of eventual cleanup fails without extra assumptions. Retention forever is an execution to consider.

### RT-29 · Agents, shared memory and Atomics

Extend machine states with agent clusters, shared blocks, per-agent order, shared-memory events, byte ranges, order tags, no-tear flags and host synchronization. Model all [Atomics operations](https://tc39.es/ecma262/2025/multipage/structured-data.html), read-modify-write, wait lists, permitted blocking, timeouts, notification, asynchronous wait settlement and growth of shared buffers. Host creation, termination and messaging must supply synchronization constraints.

Use [the memory model §29](https://tc39.es/ecma262/2025/multipage/memory-model.html) as a global validity condition on candidate executions. Include read-from choices by byte, valid chosen reads, coherence, tear freedom where required, happens-before and sequential consistency of atomics. Preserve consistency across observed prefixes. A sequential interleaving simulator suffices for a restricted proof only with the appropriate data-race-freedom and reduction arguments. Bounded schedule exploration supplies witnesses within its bounds. It cannot establish absence of races for all runs.

**Acceptance.** Validate message passing via aligned atomic flag operations, atomic increments with no lost updates, rejection of forbidden read witnesses, overlapping mixed-width accesses, nonblocking-agent restrictions and wake versus timeout alternatives. Include a pair of sequentially consistent store-then-load agents on two initially zero locations. If each stores one before loading the other, a pair of zero results is forbidden. Check that conclusion from the memory relation, independently of observed engine runs.

### RT-30 · Close the edition and manage change

1. **Select an edition explicitly.** Track additions, removals, changed constraints, algorithms, grammar and host hooks line by line. Include changed behavior of existing operations. For [ECMAScript 2026](https://tc39.es/ecma262/2026/), examples for initial triage include Error.isError, Math.sumPrecise, Map insertion helpers and Uint8Array base64 and hexadecimal methods. Generate the complete delta before publishing a new profile.
2. **Separate emitted helpers from native features.** A downlevel helper runs like other JavaScript under its exact library and dependency assumptions. Native syntax, polyfills and engine extensions each need their own register entries. Recognizing a name in a TypeScript declaration file does not add the corresponding runtime feature.
3. **Treat interactions as release obligations.** Generate dependency paths across the feature groups. Require a positive, a failing or abrupt case where possible, a nested interaction and a proof of the observation relation at the requested assurance level for each admitted rule. Track deliberate mutations that the checks must catch.
4. **Close packaging as well as semantics.** Include the transitive runtime imports and data digests in the isolated verification package. The [Rust verifier](../src/verify.rs) currently embeds a fixed list of numeric modules. A release must detect missing or substituted runtime dependencies in a clean environment without relying on a prebuilt local Lake tree.

**Acceptance.** Requalify a changed primitive through affected intrinsic, application and theorem dependencies. Reject a downgraded runtime masquerading as a newer one. Compare supported and excluded rows with [external suites](07-external-suites.md) and the [qualification gates](08-qualification.md). The full-edition claim stays blocked by any required gap.

## 7. Suggested delivery slices

These slices identify useful integration tests for the [roadmap](09-roadmap.md). Each later slice extends the same state, observation and proof contracts. Keep unsupported dependencies visible until implemented or excluded by the declared profile.

| Slice | Build together | End-to-end witness |
| --- | --- | --- |
| Existing pure examples | RT-01–09 at the needed operations, then the admitted parts of RT-10–15 | A verified safe-range arithmetic result beside the rounding counterexample, followed by the quota fold with explicit dense-array premises. |
| Mutable single agent | RT-10–15, initial realm and intrinsic rows from RT-18 and RT-20 | Two exported functions share a closed-over counter. One throws after updating it. The other observes the committed update. |
| User-defined protocols | RT-16–19 and the dependent collection operations | A generator yields through a proxy-backed iterator. Breaking out triggers cleanup, and cleanup changes a property observable by the caller. |
| Standard library | RT-20–25 with RT-19 jobs and host choices | Parse a record, group by identity, normalize text, then serialize through a user hook. Compare strings and property order. Separately round-trip a binary frame through aliased views. |
| Open and concurrent behavior | RT-26–29 in separate workstreams, RT-30 at every release | Runtime-created code with lexical capture, two realms with distinct constructors, weak retention alternatives and a shared-memory witness checker. |
