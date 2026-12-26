# Running the first JavaScript scripts

The [Lake executable](../Main.lean) accepts one command, `lemma run FILE`.
Use Lean 4.19.0 to build it from the repository root.

```sh
lake build lemma
.lake/build/bin/lemma run examples/runtime/hello.js
```

The [fixture](../examples/runtime/hello.js) contains one line of UTF-8
ending in LF. It prints `7` followed by LF, writes nothing to stderr and
exits with status 0. Copy the executable to a compatible system to run
scripts without the build tools.

## Accepted language

```text
Script     ::= (Declaration | Lexical | Statement)*
Declaration ::= "function" Name "(" Target? ")" Block
             | "class" Name ("extends" Name)? "{" Member* "}"
FunctionExpr ::= "function" Name? "(" Parameters? ")" Block
ClassExpr  ::= "class" Name? ("extends" Name)? "{" Member* "}"
Member     ::= ";" | "static" Block
             | "static"? (Key | PrivateName) ("=" Expr)? ";"
             | "static"? ("get" | "set")? (Key | PrivateName) "(" Parameters? ")" Block
Parameters ::= Parameter ("," Parameter)* ","?
Parameter  ::= Target ("=" Expr)?
Arguments  ::= "(" (Expr ("," Expr)* ","?)? ")"
Key        ::= Name | Decimal | StringLiteral | "[" Expr "]"
PrivateName ::= "#" Name
Block      ::= "{" (Lexical | Statement)* "}"
Lexical    ::= "let" Binding ("," Binding)* ";"
             | "const" Init ("," Init)* ";"
Binding    ::= Name | Init
Init       ::= Target "=" Expr
Target     ::= Name | ArrayPattern | ObjectPattern
Statement  ::= "(" FunctionExpr ")" Arguments ";" | ";" | Block | "console" "." "log" "(" Expr ")" ";"
             | Name Arguments ";" | Name AssignOp Expr ";"
             | Name ";" | StringLiteral ";" | "throw" Expr ";"
             | "try" Block (Catch Finally? | Finally)
             | "new" (Name | ClassExpr | FunctionExpr | "(" Expr ")") Arguments? ";" | "super" Arguments ";"
             | Atom Access+ ";" | Atom Access+ AssignOp Expr ";" | "delete" Atom Access+ ";"
             | ArrayPattern "=" Expr ";" | "(" Target "=" Expr ")" ";"
             | "if" "(" Expr ")" Statement ("else" Statement)?
             | "return" Expr? ";"  (inside a function only)
Catch      ::= "catch" ("(" Target ")")? Block
Finally    ::= "finally" Block
Expr       ::= (Name | Atom Access+ | "super" ("." Name | "[" Expr "]")) AssignOp Expr
             | Sum (("instanceof" | "in") Sum)* | PrivateName "in" Sum
AssignOp   ::= "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "**="
             | "<<=" | ">>=" | ">>>=" | "&=" | "|=" | "^=" | "&&=" | "||=" | "??="
Sum        ::= Product ("+" Product)*
Product    ::= Unary ("*" Unary)*
Unary      ::= "!" Unary | "delete" Atom Access+ | Atom Access*
Access     ::= Arguments | ("." (Name | PrivateName) | "[" Expr "]") Arguments?
Atom       ::= Decimal | StringLiteral | "(" Expr ")" | "true" | "false" | "null"
             | Name | Name Arguments | ArrayLiteral | ObjectLiteral | ClassExpr | FunctionExpr
             | "new" (Name | ClassExpr | FunctionExpr | "(" Expr ")") Arguments?
             | "this" | "super" Arguments | "super" ("." Name | "[" Expr "]") Arguments?
Name       ::= IdentifierStart IdentifierPart*
Decimal    ::= "0" | [1-9] [0-9]{0,8}
```

The [lexer](../Lemma/Script/Lex.lean) accepts ECMAScript whitespace, CR,
LF, U+2028 and U+2029. Line and block comments are supported. A hashbang
requires literal `#!` at byte zero. A preceding UTF-8 BOM counts as whitespace
and prevents the hashbang. Decimal literals range from 0 to 999,999,999.

[Identifier scanning](../Lemma/Script/Characters.lean) uses the Unicode 16
`ID_Start` and `ID_Continue` tables plus the ECMAScript additions for dollar,
underscore and noninitial join controls. A code point can be written
literally or with a `\uXXXX` or `\u{...}` escape. For example, `π` and
`\u03C0` name the same binding. Names are case sensitive and retain their
original normalization. The lexer excludes reserved words and some built-ins.
The parser reserves `console` and `log` for the host. Private identifiers
use the same Unicode rules after `#`. Semicolons are explicit.

[flip.js](../examples/runtime/flip.js) prints `false` and then `true`.
Top-level functions are available throughout the script, with the last
declaration of a name taking precedence. Each call has a fresh scope.
Top-level declarations accept zero or one parameter. A missing argument supplies
`undefined`. A call used as a statement runs for its side
effects and discards its result. A binding can hold a reference to a
top-level function, class method, supported Object operation or error
constructor. Additional arguments are evaluated in order.
An anonymous or named function expression accepts multiple parameters,
patterns and defaults. Each evaluation creates a fresh callable with its
own prototype. The body sees the live bindings from its definition.
An explicit name supports recursion inside the function. An inferred
name such as `scale` below is visible through `.name`.

```js
const scale = function (factor) {
  return function (value) { return factor * value; };
};
console.log(scale(3)(4)); // 12
```

Function expressions support immediate calls, `new`, `call`, `apply` and
`bind`. A bound constructor prepends its arguments and ignores the bound
receiver when invoked with `new`. Nested function declarations, general
arrow functions, rest parameters, sloppy global receiver substitution
and implicit boxing remain outside the subset. Modifying properties on
a function's original prototype is supported. Replacing the prototype
object for future instances is outside this subset.
Negation tests truthiness. Arithmetic converts Booleans to 0 or 1.

### Strict mode and errors

An unescaped `"use strict";` or `'use strict';` in the initial sequence
of string statements enables strict mode for the Script or function.
Functions inherit the mode of their declaration. A directive in a function
with a destructured parameter is a syntax error. The runtime checks strict
reserved names and rejects bindings or writes to `eval` and `arguments`
in strict code. Reading those special values is still unsupported.

In strict code, writing the global `undefined` throws a `TypeError`.
Assigning to an unresolved name throws a `ReferenceError` after the
right side runs. Creating implicit globals remains unsupported.
For example, this script throws a `TypeError` when `update` runs.

```js
function update() {
  "use strict";
  undefined = 3;
}
update();
```

`throw` evaluates one expression on the same line. A `catch` can omit its
binding, bind the thrown value to a local name or destructure it. Rethrowing
an error preserves its identity. Exceptions from a catch parameter or body
continue to the next enclosing handler. The `finally` block runs on normal
completion, return and throw. A return or throw from that block replaces
the pending completion. Resource limits and unsupported operations bypass
script handlers.

```js
function InvalidPort(port) {
  this.name = "InvalidPort";
  this.message = "Invalid port " + port;
}
try {
  throw new InvalidPort(0);
} catch (err) {
  if (err instanceof InvalidPort) console.log(err.message);
  else throw err;
} finally {
  console.log("done");
}
```

The [seven built-in error constructors](../test/test262/README.md#shared-script-harness)
accept an optional primitive message with or without `new`. The runtime
exposes `name`, `message`, `constructor` and `instanceof` for these errors.
Implementation-specific messages from implicit faults and stack traces
are unsupported. A top-level declaration such as
`class InvalidPort extends RangeError {}` uses the default derived
constructor. It inherits the base error's name and message behavior.
Calling a class without `new` throws a TypeError.

A function invoked with `new` can assign fields using `this.key = expression;`.
Returning an object replaces the receiver. Returning a primitive keeps it.

### Classes and inheritance

[classes.js](../examples/runtime/classes.js) creates a counter with a step
of two. The subclass forwards the starting value to its parent, calls
the parent method with the same receiver, and reads a getter. It prints
`5`, `10` and `1` on separate lines.

Named class declarations at the top level and class expressions support
a named base, a single constructor, public and private fields, methods,
getters, setters and static blocks. Class code is
strict. The outer class binding stays uninitialized until definition
finishes. Static fields and blocks run in source order. Class methods and
constructors accept multiple parameters, destructuring and defaults.
Instance methods share field updates with aliases of the same object.

```js
class InvalidPort extends RangeError {
  constructor(port) {
    super("Invalid port " + port);
    this.name = "InvalidPort";
    this.port = port;
  }
}
const error = new InvalidPort(0);
console.log(error.message);
console.log(error instanceof RangeError);
```

Base fields run before the base constructor's parameters and body.
Derived fields run immediately after the parent constructor succeeds
and binds `this`. The default derived constructor forwards all arguments.
An explicit derived constructor that reads `this` before `super()`,
initializes it twice or falls through without initializing it throws a
`ReferenceError`. It may instead return an object. Returning any primitive
other than `undefined` from a derived constructor throws a `TypeError`.
`super.method()` starts lookup at the declaring class's parent, keeping
the original receiver. A superclass call can propagate errors to a catch.

### Private fields and computed members

[private-counter.js](../examples/runtime/private-counter.js) prints
`7`, `1`, `true` and `false`. Its anonymous class takes its display name
from the binding. A named expression such as `const A = class Inner {};`
binds `Inner` inside the class only. Each evaluation creates a distinct
constructor and private names, even when a factory returns the same class
expression repeatedly.

```js
const key = "read";
const Box = class {
  #value = 7;
  [key]() { return this.#value; }
  static hasValue(candidate) { return #value in candidate; }
};
const box = new Box();
console.log(box[key]());
console.log(Box.hasValue(box));
```

An instance or static private field is accessible only in its declaring
class's lexical scope. A read or write on a receiver without that field
throws a `TypeError`. The check `#value in candidate` also requires an object.
Private fields are separate from string properties and object rest. A
subclass can declare a distinct private field with the same spelling.

Computed names on public fields, methods and accessors run once per class
definition, in source order, before static initialization. Bracket access
evaluates the receiver and then the key, including on compound writes.
Keys can be primitive values convertible to strings without surrogate
code units, or `Symbol.species`. The well-known symbol is distinct from a
string with the same display name. Other symbols and object-to-primitive
key conversion remain unsupported.

### Private methods, accessors and super writes

[score.js](../examples/runtime/score.js) uses a private getter and setter
to update the parent class's score. A private method adds a bonus through
`super.points += amount`. The two plays and the final score print
`4`, `7` and `7`.

Private methods and accessors are available before the first instance
field initializer runs. Their static counterparts are available before
static fields and blocks run. A getter and setter may share one private
name if both are static or both are instance members. Other duplicate
private names are syntax errors. A private brand check such as `#total in obj`
never invokes the getter. Calling a method on the wrong receiver, writing
to a private method, or using a missing half of a private accessor throws
a `TypeError`. A private field or getter can also supply a class method for
a call such as `this.#fn()`.

If a base constructor returns an existing plain object, private methods,
accessors and fields of the derived class attach to that object. Aliases
share the private members. Object rest creates a fresh object without them.
Adding the same private member twice throws a `TypeError`.

Both `super.x = value` and `super[key] += amount` start lookup at the
parent of the class defining the method. A parent setter runs with the
current receiver as `this`. For a writable data property the write updates
or creates a field on the receiver. A compound assignment evaluates its
key once, reads the parent property, evaluates the right side and writes
the result. Logical assignments can skip the right side and the write.
Private names on `super` are syntax errors.

Async and generator methods, spread arguments, rest parameters and
replacing an object's prototype remain unsupported.
Explicit semicolons are required between fields.

### Property descriptors and detached calls

[descriptors.js](../examples/runtime/descriptors.js) prints `5`, `false`,
`false` and `true`. It defines a writable property, prevents additions,
updates the existing property with a detached method and freezes the result.

```js
class Meter {
  add(amount) { return this.count += amount; }
}
const meter = new Meter();
Object.defineProperty(meter, "count", { value: 2, writable: true });
const add = meter.add;
Object.preventExtensions(meter);
console.log(add.call(meter, 3));
```

A direct call such as `add(3)` supplies `undefined` as the class method's
`this`. It throws here because the method reads `this.count`. Use
`add.call(meter, 3)`, `add.apply(meter, [3])` or save
`const increment = add.bind(meter, 3);` and call `increment()`. A method
retains its lexical scope, private names and home class for `super`.
Assigning the method to a property and calling it there supplies the new
receiver. Class methods cannot be constructed with `new`.

The [Object operations](../Lemma/Script/Objects.lean) use the
[ordinary heap algorithms](../Lemma/Source/Heap/Object.lean) for plain
objects, arrays, class instances, class constructors and their prototypes.

- `Object.defineProperty` and `Object.defineProperties` accept data or
  accessor descriptors. Getters and setters can be function expressions,
  declared functions or class methods. Omitted flags on a new property default to false.
  Omitted flags on an existing property retain their values when the
  descriptor stays the same kind. Invalid changes throw a `TypeError`.
- `Object.getOwnPropertyDescriptor` and `Object.getOwnPropertyDescriptors`
  return fresh objects. Reading the descriptor never calls the property's
  getter. `Object.hasOwn`, `Object.keys` and `Object.getOwnPropertyNames`
  query own properties. Numeric indices precede other names in creation
  order. `Object.keys` and object rest include only enumerable properties.
- `Object.preventExtensions` blocks new properties. `Object.seal` also
  makes existing properties non-configurable. `Object.freeze` additionally
  makes data properties non-writable. Accessor setters can still run.
  Query these states with `Object.isExtensible`, `Object.isSealed` and
  `Object.isFrozen`. A refused ordinary assignment silently leaves the
  property unchanged in sloppy code. A refused `delete` returns false.
  Both throw a `TypeError` in strict code.

The pinned suite includes the [TC39 proposal for non-extensible objects
and private elements](https://github.com/tc39/proposal-nonextensible-applies-to-private).
Lemma follows that proposal for new private fields, methods and accessors
on non-extensible receivers. The [ECMAScript 2025 default](https://tc39.es/ecma262/2025/multipage/abstract-operations.html#sec-hostensurecanaddprivateelement)
and Node 24 permit this addition. Existing private fields remain writable
after freezing.

Descriptor conversion reads `enumerable`, `configurable`, `value`,
`writable`, `get` and `set` in that order. Each read can call an own or
inherited getter. Earlier getters can change which later fields exist.
A non-callable accessor other than `undefined` throws immediately. Mixing
data and accessor fields throws after the last field has been read.

```js
const descriptor = {
  get value() { this.writable = true; return 3; }
};
const obj = {};
Object.defineProperty(obj, "x", descriptor);
obj.x += 1;
console.log(obj.x); // 4
```

`Object.defineProperties` collects the source's own keys, checks each
key's enumerability when visited, and converts all selected descriptors
before applying any of them. A conversion error preserves getter side
effects. A later definition error also preserves earlier definitions.
Use `Object.getOwnPropertySymbols` to inspect `Symbol.species` keys.
Proxies and implicit conversion of object keys remain unsupported. Descriptor reads also work on primitive strings.

### Arrays

[arrays.js](../examples/runtime/arrays.js) prints `5`, `false`, `7` and
`true`. Both names refer to the same array. After a push, a descriptor
getter reads its length and supplies a value for index 4. Index 3 is
still absent. Reading a hole produces `undefined`, while `Object.hasOwn`
and `in` distinguish a hole from a stored `undefined`.

- Literals, `Array`, `new Array`, `Array.of`, array rest and the key lists
  from `Object.keys` and `Object.getOwnPropertyNames` allocate fresh arrays.
  Use `Array.isArray` to check the type and `Object.is` to compare identity.
  `Array.of.call(C, ...)` calls a declared constructor with the item count,
  defines the indices on its result and sets the length last.
- A write to an index from 0 through 4294967294 can grow the length.
  Deleting an element leaves the length unchanged. Invalid numeric lengths
  throw `RangeError`. Shrinking deletes indices in descending order and
  stops just above the first non-configurable index it encounters.
- `push`, `pop`, `shift`, `unshift`, `reverse`, `fill`, `copyWithin` and
  `splice` mutate the receiver. `slice` returns a shallow copy. Indexed reads
  and writes can run accessors. A refused method write or deletion throws
  even in sloppy mode. Completed changes survive the exception.
- `apply` accepts an array, `null` or `undefined`. It snapshots array length
  before reading the arguments. Destructuring follows the live length
  until the iterator is exhausted.

### Array prototype and species

[species.js](../examples/runtime/species.js) prints `8`, `false` and
`true`. It borrows `Array.prototype.push`, then uses a closure to double
the elements. The subclass's static `Symbol.species` getter selects
an ordinary array for the result.

`Array.prototype` is a shared array. Its methods are writable, configurable
and non-enumerable. A hole can expose an inherited index. Replacing or
deleting a method affects subsequent lookups in the same realm. Use
`Object.getPrototypeOf` to inspect an array or class instance. Methods
can also be borrowed by ordinary objects with a supported `length`.

- `concat` appends arrays and individual values to a fresh result and
  preserves holes. Each input array's length is read when it is reached.
- `map`, `filter` and `forEach` read the length once, then test each
  index as they reach it. They pass the value, index and receiver to
  the callback. `map` preserves holes. `filter` packs selected values
  consecutively. `forEach` returns `undefined`.
- `flat` skips holes and flattens nested arrays to the requested depth,
  one level by default. `flatMap` calls the mapper on each present input
  and flattens the returned values one level.
- For arrays, `concat`, `slice`, `splice`, `map`, `filter`, `flat` and
  `flatMap` read the receiver's `constructor`, then its `Symbol.species`
  if present. Array subclasses normally preserve their type. A null or
  undefined species selects
  `Array`. An invalid species throws a `TypeError`. Exceptions from
  getters and constructors propagate before any elements are copied.
- The constructor receives the requested result length, initially zero
  for `concat`, `filter`, `flat` and `flatMap`. Only `concat`, `slice` and
  `splice` set the result's length after copying. Borrowed calls on
  non-arrays skip species lookup.

Operations that plan an index traversal are limited to input lengths
of 16,384. Sparse storage, direct indexed access, `push` and `pop` do
not have this limit. The usual execution budget still applies.
Primitive receivers, boxed species constructors and
`Symbol.isConcatSpreadable` remain unsupported. Methods such as `sort`
and `join` have descriptors but their algorithms are still unsupported.

### Lexical scope

[Lexical declarations](https://tc39.es/ecma262/2025/#sec-let-and-const-declarations)
can appear in scripts, function bodies and blocks. Use braces around a
declaration in an `if` arm. Every name in a scope is reserved on entry.
Initializers run from left to right, so `let x = 1, y = x + 1;` works.
Reading or writing a name before its declaration initializes it throws a
`ReferenceError`, even when an outer binding has the same name.
For example, `let x = 1; { let x = x; }` reads the uninitialized inner `x`.

`let x;` initializes `x` to `undefined`. Each `const` requires an initializer.
The parser rejects duplicate lexical names in the same scope before execution.
Assignments associate to the right and yield the assigned value. For
`x += f(1)`, the machine saves the old value of `x` before calling `f`.
Logical assignments evaluate the right side and write only when the old
value is truthy (`&&=`), falsy (`||=`) or nullish (`??=`). A skipped write
leaves a constant untouched. An attempted write to a constant throws a
`TypeError`. Name assignments require an existing lexical binding or parameter.
[bindings.js](../examples/runtime/bindings.js) shows a function updating
`total` using the script's `price`, even though the calling block shadows `price`.

### Destructuring

[patterns.js](../examples/runtime/patterns.js) combines nested parameter
patterns, rest, defaults and compound assignments. Patterns also work in
initialized declarations and standalone assignments.

```js
let a = 2, b = 3;
[a, b] = [b, a];
const {price: cost, units = 1, ...details} = {price: 4, name: "tea"};
({price: a} = {price: cost});
console.log(details.name);
console.log(a *= units);
```

Array patterns consume arrays or strings. Commas can skip elements,
and a final `...target` collects the remainder. Strings iterate by Unicode
code point, while indexed reads use UTF-16 code units. Object patterns
support shorthand names, aliases, nested patterns and a final `...name`
for remaining own fields. Defaults run only for `undefined`, in order,
so a later default can use an earlier binding. Literal elements are evaluated
before pattern assignment. Indexed getters run as the pattern advances.
Parameter defaults run before the function's body scope is entered.

Array literals allow elisions such as `[1,,3]`. Plain object literals
accept shorthand names, key-value pairs and getters and setters. Data
and accessor keys can be computed, including `[Symbol.species]`. Object
rest includes enumerable symbol properties. The subset excludes spread
literals, private names or `super` inside inline functions and literal
accessors, custom iterators, general prototype mutation, implicit object
conversion, aggregate console output and destructuring embedded in a
larger expression.

### Control flow

[choose.js](../examples/runtime/choose.js) prints `hello` and then `fallback`.
The [ECMA-262 IfStatement](https://tc39.es/ecma262/2025/#sec-if-statement)
evaluates its condition once. Zero, NaN, false, null, undefined and the empty string select
the false path. Both paths must parse, but only the chosen path executes.
For example, `function f(x){ if (x) return 1; else return missing; }`
returns 1 for `f(true)` and throws a reference error for `f(false)`.
An `else` binds to the nearest unmatched `if`. Blocks and conditionals can
appear both at the top level and inside functions.

Statements in a [block](https://tc39.es/ecma262/2025/#sec-block) run in
source order. A [return](https://tc39.es/ecma262/2025/#sec-return-statement)
exits the current function, skipping the rest of its body even across nested
blocks. A return expression must start on the same line as `return`.
Both `return;` and reaching the end of the function yield `undefined`.
That value can be printed, passed to another function or used in an
expression. The global name `undefined` also denotes this value unless shadowed.
[announce.js](../examples/runtime/announce.js) prints `empty`, `hello` and
`undefined` on separate lines.

[Strings](../Lemma/Script/Strings.lean) use single or double quotes.
Escapes include `\n`, `\xHH`, `\uHHHH`, `\u{...}` and backslash line
continuations. Legacy decimal and octal escapes are unsupported. With a
string operand, `+` concatenates the primitive operands after conversion
to text. Multiplication converts strings to Numbers. For example,
`console.log("total " + "2.5" * 2);` prints `total 5`.
Each computed string is limited to 16,384 UTF-16 code units to bound
growth from repeated calls.

The file limit is 4,096 bytes. One open handle supplies at most 4,097
bytes so the host can detect oversize input. The [lexer](../Lemma/Script/Lex.lean)
and [file parser](../Lemma/Script/Functions.lean) check through EOF before execution.
Tokens and syntax nodes use zero-based half-open byte spans. Diagnostics
show one-based line and byte column. CRLF counts as one line break.

| Status | Observation |
| ---: | --- |
| 0 | One LF after each decimal, Boolean, string, null or undefined value in execution order. The empty script is silent. |
| 1 | Malformed input in the grammar, invalid UTF-8 at the scanned token or a modeled throw. |
| 2 | Unsupported construct or output outside the safe integer range. |
| 3 | Input, string or execution limit reached. |
| 64 | Expected `lemma run FILE`. |
| 66 | File or stream IO failed. |

A malformed second statement such as `console.log(1 + );` prevents all
output. The first unsupported token also stops parsing. A rejection does
not classify the whole file under the full ECMAScript grammar.

## Pure execution and file output

Import `Lemma.Script.Run` to use `Lemma.Script.runFileBytes bytes host fuel`.
It returns a diagnostic or a sequence of log events and a completion.
For arithmetic scripts the [step function](../Lemma/Script/Eval.lean) resolves the console
binding, evaluates the argument left to right and emits a Number event.
The [extended machine](../Lemma/Script/Run.lean) also emits Boolean, string, null and undefined events.
The model provides two hosts. The executable uses `.console`. The
`.missing` host throws a reference error on lookup. A depleted budget
preserves the event prefix and reports `.exhausted`. The CLI supplies
8,192 steps. For an arithmetic log with `n` binary operations and `g` groups the
machine uses `4n + g + 3` steps, including lookup and logging.

All admitted literals fit exactly in binary64. The [Number operations](../Lemma/Runtime/Arithmetic.lean)
round after each operation using [integer arithmetic](../Lemma/Runtime/Binary64.lean).
The host writes strings as UTF-8. It replaces unpaired surrogates with
U+FFFD only when writing output. String events preserve the original code
units. The host prints lowercase Booleans and formats safe integer results, at most 9,007,199,254,740,991
in magnitude. It prepares all lines before writing them. An unsupported
result leaves stdout empty. This host policy excludes general Number
formatting, object coercion and user-replaceable console methods.

## Check the example proof

From the repository root with Lean 4.19.0, Node 22 and Make on PATH, run
`make proof`. The [replay](../test/runtime/proof.mjs) regenerates the
[declaration](../examples/runtime/HelloProof.lean), compares its contents
with the committed file, compiles it in a temporary directory and checks
the imported theorem in a fresh Lean process. No npm packages are needed.

The [Lean generator](../test/runtime/Generate.lean) takes two files. One
contains the exact source bytes. The other supplies [one expected console
value](../examples/runtime/hello.expected), a nonnegative safe integer in
decimal followed by LF. The generator imports the syntax types only.
It writes a proposition and proof to stdout. To inspect them directly, run

```sh
lake build
lake env lean --run test/runtime/Generate.lean examples/runtime/hello.js examples/runtime/hello.expected
lake env lean examples/runtime/HelloProof.lean
```

In `Lemma.Script`, the proposition of `HelloProof.result` is equivalent to

```lean
Executes "console.log(1 + 2 * 3);\n".toUTF8.data.toList .console [.log (.ofNat 7)]
```

The generated theorem spells out all 24 bytes. It uses `by decide +kernel`
to check the normal result at the same step budget as the executable,
then applies `run_sound`. The [independent review](../test/runtime/Review.lean)
reconstructs the statement from a literal string and a fixed event. It
compares the kernel expressions before reducing execution, then checks
the proof application, named dependencies and transitive axioms. A proof
for different bytes fails even if it has the same output. The reviewed
roots use only `propext` and `Quot.sound`.

### What follows from the proof

The [execution lemmas](../Lemma/Script/Proofs.lean) define `Executes` by
successful parsing and a complete finite execution starting at the first
statement. Reaching the empty statement list is the only normal endpoint.
`Executes.exact_trace` rules out any different complete trace, and
`executes_iff` relates this definition to a successful bounded run.
An exhausted run cannot on its own establish divergence.

For the console host, `parsed_trace` identifies the whole trace by
evaluating each expression recursively in order. The cost is exact.
`normal_iff` proves that a run completes normally with a given trace
exactly when the budget covers `steps p` and the events equal `trace p`.
With less fuel, `insufficient_steps` proves exhaustion and a strict prefix
of the events. For example, the fixture needs 11 steps. Ten leave its
single event pending.

### Why the default budget suffices for arithmetic

The [scanner](../Lemma/Script/Lex.lean) produces at most one token per
input byte plus the end marker. The [parser](../Lemma/Script/Parse.lean)
accounts for the tokens consumed by every expression and the six tokens
surrounding each argument. An expression costs at most twice its token
count minus one step. The surrounding tokens cover lookup and logging.
For any successful parse of `bytes` into `p`, `parsed_steps` proves

```lean
steps p ≤ 2 * bytes.length ∧ 2 * bytes.length ≤ defaultFuel
```

Thus `default_run` guarantees normal completion with the entire trace
for every script accepted by `Lemma.Script.parse` under the fixed console model. A 4,096-byte
test with 2,040 additions needs 8,163 steps. The default is 8,192.

[arithmetic_file](../Lemma/Script/Flip.lean) transfers this guarantee to the
file runner. The extended grammar includes recursion and can exhaust the
budget. The separate `Functions.flip_twice` theorem checks both Boolean
inputs using the full file runner and the default budget.

The bound counts evaluator transitions. It gives no time or memory
guarantee for the parser, arithmetic or native process. The host can
still reject Number values it cannot print. The proof uses the model's
parser and Number operations. Agreement with ECMAScript, the native
compiler, filesystem and terminal remain separate obligations. The
comparison of the actual printed bytes is a host test.

## Checks and scope

```sh
make runtime
```

Node 22 drives the tests only. No npm packages are needed for this command.
[Syntax examples](../test/runtime/Parse.lean) check spans, precedence,
associativity, malformed bytes and unsupported syntax.
[Execution examples](../test/runtime/Eval.lean) check event order,
rounding at 2^53, throws and exhaustion using kernel decisions.
[CLI tests](../test/runtime/cli.mjs) copy the executable into a temporary
directory, clear its environment and compare raw output and status.
They also check 128 small arithmetic results independently with BigInts.
The [assignment tests](../test/runtime/assignments.mjs) compare 100 calls
with Node and check diagnostics for unsupported property operations.

The reference is [ECMA-262 2025](../specs/04-ecmascript-runtime.md),
particularly the lexical grammar, primary and arithmetic expressions,
expression statements, the Script goal and Number operations. The console
binding and file protocol are host choices. The parser's correspondence
to the complete specification, broader Test262 coverage, native code
generation and the operating system remain outside the checked examples.
