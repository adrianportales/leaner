# JavaScript to Lean 4

Leaner targets the module grammar and strict semantics of
[ECMA-262, 16th edition](https://262.ecma-international.org/16.0/).
It accepts a subset. It translates functions to an executable Lean machine
so proofs can cover returns, exceptions, mutation and control flow.
The [TypeScript front end](semantics.md) has a separate input language,
runtime representation and assurance boundary.

## Check a program

With Rust, Node 22.13 or newer, npm and Lean 4.19.0 on PATH, run these
commands from the checkout.

```sh
npm ci
cargo build --locked
target/debug/leaner --verify --namespace Factorial examples/javascript/factorial.js
target/debug/leaner --certify --namespace Budget examples/javascript/affordable.js \
  -o examples/javascript/Budget.lean --check
lake build JavaScriptProofs
lake env lean test/javascript-audit.lean
```

On Windows the executable is `target\debug\leaner.exe`. The CLI accepts
UTF-8 `.js` and `.mjs` modules. Use `--javascript -` for stdin. Pass
`--namespace Name` to change the default `Generated` namespace.
Use `-o Name.lean` to write a file. Keep your proofs in a different file.
Choose a fresh namespace, then build the project that imports your output.
For example, use `Addition` for `add`. Lean already defines `Add.add`.

| Command | Evidence |
| --- | --- |
| Ordinary translation | Acorn accepted the syntax and Rust lowered the supported constructs. |
| `--check -o FILE` | The new translation and the previous output are byte-identical. |
| `--verify` | Lean checked the generated module against the compiler's embedded runtime in a fresh directory. |
| `--certify` | Lean additionally checked a source derivation from the embedded bytes and its relation to the generated body for a supported proof grammar. |
| Proof replay | Lean checked a specific property stated by the proof author, with that property's hypotheses. |

`--certify` implies `--verify`. Either can be combined with freshness
checking. Each fresh verification rebuilds the required imports and can
take several minutes. A rejected input, missing tool, timeout or failed
proof leaves the previous file in place. `--json` emits diagnostics on
stderr. Examples include `JS_SYNTAX` for parser errors, `JS_UNSUPPORTED`
for unsupported syntax, `JS_FREE` for unresolved names, `JS_LINK` for link
errors and `JS_CERTIFICATE` for a missing proof grammar. A failed Lean check
is reported separately from an exception in the modeled program.

The [adapter](../src/javascript.cjs) sends syntax, literal binary64 words
and string code units to Rust. Neither parser nor compiler evaluates
input JavaScript. The verifier runs the trusted Lean executable on generated
code. Keep the compiler, tools and parser packages under your control.
For a relocated installation set `LEANER_ACORN` to the absolute directory
of the pinned Acorn 8.15.0 package and `LEAN` to the Lean executable.

## Write a proof

The [budget example](../examples/javascript/affordable.js) compares two
BigInts. Its [generated file](../examples/javascript/Budget.lean) contains
the module hash, a function `Budget.affordable`, the exact source bytes
and the certificate `Budget.affordable_correct`. After the build above,
save this as `Example.lean` and run `lake env lean Example.lean`.

```lean
import JavaScriptProofs
open Leaner.Source

example (balance cost : Int) (h : balance < cost * 2) :
    Local.Observes (Budget.affordable [.bigint balance, .bigint cost])
      [.returned (.bool false)] := by
  rw [JavaScriptProofs.affordable]
  simp [Int.not_le.mpr h]
```

See [the worked proofs](../examples/javascript/JavaScriptProofs.lean)
for a theorem that also fixes the exact source string independently, a
signed-zero counterexample, a zero-divisor fault and a proof for a recursive
function. The [addition example](../examples/javascript/add.js) proves
Number commutativity, string concatenation and both orders of mixed
Number/BigInt failure. Its `add_source` theorem compares the exact module
with the compiled function for every list of primitive arguments.
The [difference example](../examples/javascript/difference.js) proves
that `(x + 2) - x` returns 2 for integer Numbers when both `x` and
`x + 2` are in the safe range. At `x = 9007199254740991` the result is 1.
The [guarded division](../examples/javascript/guarded.js) proof shows that
short-circuiting avoids dividing by zero and agrees on BigInts with the
[conditional](../examples/javascript/safe.js). For all primitive pairs,
[nullish coalescing](../examples/javascript/coalesce.js) agrees with the
[loose null test](../examples/javascript/defaultIfNull.js). Both preserve
zero, false and the empty string.

For checked byte claims compare the bytes against the actual
deployment input. The file hash alone cannot authenticate that input.

Each function accepts a `List Leaner.Source.Value` of actual arguments
and produces a `Leaner.Source.Local.Stmt`. Values are `.undefined`, `.null`,
`.bool`, `.bigint`, `.number` (binary64, with both zero signs and one NaN)
or `.string` (a list of UTF-16 code units). Exported primitive constants
are Lean values. Names are quoted or encoded to avoid Lean keywords and
compiler-generated names.

`Local.Observes s events` means the [machine](../Leaner/Source/Local.lean)
can start and finish with exactly that list of events. A terminal event
records a returned value, a thrown primitive or an exception kind. To
inspect a computation, call `Local.start s` and pass its successful state
to `Local.machine.run fuel state`. When the resulting state is still active,
resume with more fuel. A fuel limit gives no evidence of divergence.
`Local.observes_iff` connects completed runs to the unbounded proposition,
and `Local.Observes.unique` proves uniqueness of complete observations.

## Exact-source certificate coverage

The [Rust witness generator](../src/javascript/certificate.rs) selects a
candidate. The [Lean readers](../Leaner/Source/Local) check the original
byte list, bindings and derivation. Definitional equality ties the proof
to the generated target. A valid certificate is specific to the grammar,
the indicated arity and domain, the independent source relation, and the
modeled value operations. It does not independently prove the complete
ECMAScript standard or a deployed engine correct.

Use one named `export function`, ASCII identifiers, explicit semicolons,
spaces, tabs or line breaks and no comments. A line break immediately
after `return` ends that statement. The ordinary compiler supports a wider
grammar. The following are the main certificate forms.

| Body | Inputs |
| --- | --- |
| One return using `!`, `&&`, `\|\|`, Boolean literals and parameters | One or two Booleans |
| One direct query using `Number.isNaN`, `isFinite`, `isInteger` or `isSafeInteger` on `Number`, or `Boolean(x)`, `typeof x`, `void x`, `!x`, `!!x` | One modeled primitive |
| `Object.is(x,y)`, `x === y`, `x !== y` in parameter order | Two modeled primitives |
| Arithmetic with parameters, unsigned decimal integer Number or BigInt literals, parentheses, `+`, `-`, `*`, `/` and `%` | One or two parameters, arbitrary modeled primitive arguments including omitted and surplus values |
| Nested comparisons, arithmetic, `!`, `&&`, `\|\|`, `??`, `?:`, Boolean, null, undefined, NaN and Infinity | One or two parameters and arbitrary modeled primitive arguments |
| One comparison of BigInt arithmetic expressions, optionally selecting two arithmetic results with `?:` | Additional specialization for two BigInts |
| A `while (n > 0n)` loop with an unsigned BigInt seed, accumulator update and unit decrement | A BigInt counter, with termination and cost bounds for the worked factorial |
| One local `const` arithmetic initializer and a return using that binding | Two BigInts |
| An `if` comparison with a return in each arm, or an early return followed by a final return | Two BigInts |
| A direct call with two arithmetic arguments to one private arithmetic helper in the same module | Two BigInts |

For the last form, the helper can appear before or after the export.
See [invoice](../examples/javascript/invoice.js) and
[product](../examples/javascript/product.js) for proof transfer between
an internal call and a separate export. Arithmetic leaves in BigInt
comparisons, bindings, branches and calls use BigInt literals.

The canonical [negation](../examples/javascript/negate.js),
[grant](../examples/javascript/grant.js) and `compute` examples use
dedicated grammars. More specific checkers take precedence. For general
arithmetic that also fits the two-BigInt grammar, `f_correct` is the
BigInt theorem and `f_arithmetic_correct` covers the primitive domain.
Where Boolean or BigInt predicate checks also fit the conditional grammar,
`f_conditional_correct` covers all modeled primitives. Lean checks the
proposed binary64 words against the decimal source digits. The
[iterative factorial](../examples/javascript/iterative.js) proof connects
the checked source to the [recursive implementation](../examples/javascript/factorial.js).
The [triangular sum](../examples/javascript/triangle.js) proof gives a
closed form and handles nonpositive inputs separately.
Read the actual theorem type.
A proof about BigInts says nothing about a caller passing Numbers to a
BigInt operation. The [factorial](../examples/javascript/factorial.js)
and [positive sum](../examples/javascript/positive.js) proofs concern
generated programs and retain the ordinary compiler trust assumption.

## Ordinary execution coverage

- Named functions, top-level constant arrows, literal primitive constants,
  named and default exports, aliases and direct calls including recursion.
  A file without export declarations exposes named functions as internal
  verification entry points. This adds no JavaScript exports.
- Positional and rest parameters, default expressions, missing arguments,
  evaluated extra arguments and read-only access to the strict unmapped
  `arguments` object in ordinary functions. `var` hoisting, lexical `let`
  and `const` scope, the temporal dead zone, flat binding patterns,
  defaults and elisions.
- Sequences, conditional expressions, short-circuit operators, numeric,
  comparison, bitwise and assignment operators, updates and template
  substitutions. Exponentiation accepts dynamic exponents. Mixing numeric
  types throws and a negative BigInt exponent throws a RangeError.
- Blocks, `if`, `switch` with fallthrough, `while`, `do`, `for`, `for...of`
  on supported arrays and strings, `for...in` over supported own
  enumerable keys, labelled breaks and continues, return,
  throwing primitives, binding-free catch and `finally`. The machine
  distinguishes ReferenceError, TypeError, RangeError, SyntaxError and URIError.
- Dense arrays and flat plain records with primitive fields. Fixed
  properties use separate hidden cells. Resizable arrays use private
  storage. Supported operations include reads, writes to existing fields,
  numeric array indices when statically safe, `at`, `join`, `toString`,
  `includes`, `indexOf`, `lastIndexOf`, `slice`, `concat`, `with`, `reverse`,
  `sort` with the default order, `fill`, `copyWithin`, `push`, `pop`,
  `shift`, `unshift`, `splice`, `toReversed`, `toSorted` and `toSpliced`.
  `for...of` checks the live length at each step.
- Inline synchronous callbacks for `map`, `filter`, `forEach`, `reduce`,
  `reduceRight`, `every`, `some`, `find`, `findLast`, `findIndex` and
  `findLastIndex`. Callbacks may change captured variables. They receive
  the live array, while the method saves its starting length. The dense
  model rejects `map` on resizable arrays that could leave holes.
- Array and call spread over supported iterables, `Array.from`,
  `Array.of`, `Array.isArray`, `Object.hasOwn`, `Object.keys`,
  `Object.values` and compact one-argument `JSON.stringify`. Enumeration
  respects numeric key order, insertion order and duplicate overwrites.
- Fixed typed arrays initialized with a dense literal, no arguments, or
  an integer length literal from 0 to 1,024. All twelve element types use
  explicit conversions, including Float16 and BigInt64. Numeric writes
  perform conversion even on invalid indices. An assignment returns its
  value before storage conversion. Buffer aliasing, detachment, shared
  memory and observable NaN payloads lie outside this model.
- Boolean, Number, BigInt and String conversion, `Object.is`, Number tests
  and constants, global `isNaN` and `isFinite`, numeric prefix parsers,
  BigInt narrowing at literal widths up to 65,536, and the four global
  URI encoders and decoders. Math covers all deterministic functions
  in this edition including `hypot`, `pow`, `f16round` and `atan2`.
  The model has no random source.
- Primitive property access and optional chaining on supported bases.
  Strings support code units and code points, `length`, `at`, character
  access, `slice`, `substring`, prefix, suffix and substring searches,
  trimming, well-formedness and repair, concatenation, string `split`,
  string replacement
  and substitution patterns. Unicode 16.0 default casing and normalization
  cover `toUpperCase`, `toLowerCase` and all four forms of `normalize`.
  The [casing](../test/javascript/generate-casing.mjs) and
  [normalization](../test/javascript/generate-normalize.mjs) generators
  pin their Unicode inputs. Repetition and padding use signed literal
  counts of magnitude at most 65,536. Formatting includes primitive
  `toString`, `valueOf`, `toFixed`, `toExponential` and `toPrecision`.
- A fresh regular expression literal used for a single `.test` call,
  with flags drawn from `dgimsuvy`. The automaton supports character
  classes, groups, alternatives, anchors, word boundaries, repetition,
  code point matching, case folding and Unicode set operations. Limits
  include 4,096 UTF-16 pattern units, 64 nested groups, 512 instructions
  and an expansion budget of 2,048. Lookaround, backreferences, Unicode
  property escapes, string-set members and reused stateful patterns
  are excluded. The [regex replay](../test/javascript/regexp.mjs) tests
  three differences with Node 22.16.0 separately. For example, the model
  matches `"A"` against `/[a&&A]/iv` because both operands undergo
  [case folding before intersection](https://tc39.es/ecma262/2025/multipage/text-processing.html#sec-compiletocharset).

The model assumes unmodified intrinsics and prototypes, primitive inputs
and sufficient memory and time. It does not reproduce engine resource
limits. Number conversion decisions can differ across implementations.
For very long inputs `parseInt` uses the exact mathematical integer before
rounding. [ECMA-262 §19.2.5](https://262.ecma-international.org/16.0/index.html#sec-parseint-string-radix)
permits approximations in specified cases. Nondecimal formatting selects
[short, round-tripping digits](https://262.ecma-international.org/16.0/index.html#sec-numeric-types-number-tostring).
For example, `(0.1).toString(12)` gives `0.124972497249724b` here and
`0.124972497249725` on Node 22.16.0. Do not infer identical formatting
on every engine from a proof against this runtime.

Some [Math operations](https://tc39.es/ecma262/2025/multipage/numbers-and-dates.html#sec-math-object)
allow implementation approximations. The integer algorithms here can
differ from a particular engine. For example, `0.5 ** -0.5` gives
`1.4142135623730951` here and `1.414213562373095` in Node 22.16.0.
Rounding over all binary64 inputs remains unproved. The
[power](../test/javascript/power.mjs),
[elementary](../test/javascript/elementary.mjs) and
[trigonometric](../test/javascript/trig.mjs) replays record exact
matches and nearby results separately. Check a proof's sensitivity to
such differences before using it with a particular engine.

## Linked modules and TypeScript emit

```sh
target/debug/leaner --verify --namespace Invoices \
  --module lib/api.js=examples/javascript/modules/lib/api.js \
  --module rates.js=examples/javascript/modules/rates.js \
  examples/javascript/modules/main.js
```

The entry ID is the basename (`stdin.js` for stdin). List every dependency
explicitly. Specifiers are relative portable paths with `.js` or `.mjs`.
The linker follows syntax in the supplied JavaScript and never searches
the host. It handles named and default imports, named re-exports,
`export *` and cycles of direct functions. Star resolution identifies the
defining binding, skips default exports and rejects requests for ambiguous
bindings. It rejects top-level effects and unsupported early reads.
Linked translation uses the ordinary execution model.

The Rust APIs `compile_javascript` and `javascript_certificate` take
`(&str, &CompileOptions)` and return code or diagnostics. The certificate
API produces a candidate which must be checked in Lean. Use
`compile_javascript_modules(entry, files, options)` with a slice of
`(logical_id, source)` pairs including the entry. Its `JavaScriptBundle`
contains Lean code, reachable module identities and ordered requests.
For a checked TypeScript project call
`build.translate_javascript(&snapshot, &options)` on the actual
[project emit](project-emit.md). This records the checked inputs and
output digests. TypeScript erasure remains a separate proof obligation.

## Reproduce the evidence

```sh
npm run test:javascript
npm run test:test262
node test/javascript/differential.mjs 20261221
node test/javascript/regexp.mjs
```

The [differential runner](../test/javascript/differential.mjs) executes
only its own bounded test programs in Node. It compares generated Lean
executions, including exact return types, zero signs, UTF-16, thrown values
and faults. The [proof audit](../test/javascript-audit.lean) checks
application statements, dependencies and transitive axioms. The
[baseline](baseline.md) records these checks and tests the installed CLI.
Sample agreement and successful elaboration provide separate evidence
from the narrow exact-byte theorems.

Full ECMAScript compatibility remains open. Major gaps include general
objects and shared aliases, getters, proxies, symbols, classes, arbitrary
closures, dynamic code, generators, async functions, promises, jobs,
host APIs, unrestricted modules and scripts with sloppy-mode behavior.
