# Running the first JavaScript scripts

The [Lake executable](../Main.lean) accepts one command, `leaner run FILE`.
Use Lean 4.19.0 to build it from the repository root.

```sh
lake build leaner
.lake/build/bin/leaner run examples/runtime/hello.js
```

The [fixture](../examples/runtime/hello.js) contains one line of UTF-8
ending in LF. It prints `7` followed by LF, writes nothing to stderr and
exits with status 0. Copy the executable to a compatible system to run
scripts without the build tools. The existing Rust compiler has its own
command line under `target/debug/leaner`.

## Accepted language

```text
Script     ::= Statement*
Statement  ::= "console" "." "log" "(" Sum ")" ";"
Sum        ::= Product ("+" Product)*
Product    ::= Atom ("*" Atom)*
Atom       ::= Decimal | "(" Sum ")"
Decimal    ::= "0" | [1-9] [0-9]{0,8}
```

The lexer accepts ASCII space, tab, vertical tab,
form feed, CR and LF between tokens. A decimal literal has value 0 to
999,999,999. Identifiers are exact. There are no comments, implicit
semicolons, declarations, modules or other calls in this grammar.

The file limit is 4,096 bytes. One open handle supplies at most 4,097
bytes so the host can detect oversize input. The [lexer](../Leaner/Script/Lex.lean)
and [parser](../Leaner/Script/Parse.lean) check through EOF before execution.
Tokens and syntax nodes use zero-based half-open byte spans. Diagnostics
show one-based line and byte column. CRLF counts as one line break.

| Status | Observation |
| ---: | --- |
| 0 | One decimal line for each call in source order. The empty script is silent. |
| 1 | Malformed input in the grammar, invalid UTF-8 at the scanned token or a modeled throw. |
| 2 | Unsupported construct or output outside the safe integer range. |
| 3 | Input or execution limit reached. |
| 64 | Expected `leaner run FILE`. |
| 66 | File or stream IO failed. |

A malformed second statement such as `console.log(1 + );` prevents all
output. The first unsupported token also stops parsing. A rejection does
not classify the whole file under the full ECMAScript grammar.

## Pure execution and file output

Import `Leaner.Script.Eval` to use `Leaner.Script.run bytes host fuel`.
It returns a diagnostic or a sequence of log events and a completion.
The [step function](../Leaner/Script/Eval.lean) resolves the console
binding, evaluates the argument left to right and emits a Number event.
The model provides two hosts. The executable uses `.console`. The
`.missing` host throws a reference error on lookup. A depleted budget
preserves the event prefix and reports `.exhausted`. The CLI supplies
8,192 steps. For a call with `n` binary operations and `g` groups the
machine uses `4n + g + 3` steps, including lookup and logging.

All admitted literals fit exactly in binary64. The [Number operations](../Leaner/Runtime/Arithmetic.lean)
round after each operation using [integer arithmetic](../Leaner/Runtime/Binary64.lean).
The host formats only safe integer results, at most 9,007,199,254,740,991
in magnitude. It prepares all lines before writing them. An unsupported
result leaves stdout empty. This host policy excludes general Number
formatting, object coercion and user-replaceable console methods.

## Checks and scope

```sh
npm run test:runtime
```

Node 22 drives the tests only. No npm packages are needed for this command.
[Syntax examples](../test/runtime/Parse.lean) check spans, precedence,
associativity, malformed bytes and unsupported syntax.
[Execution examples](../test/runtime/Eval.lean) check event order,
rounding at 2^53, throws and exhaustion using kernel decisions.
[CLI tests](../test/runtime/cli.mjs) copy the executable into a temporary
directory, clear its environment and compare raw output and status.
They also check 128 small arithmetic results independently with BigInts.

The reference is [ECMA-262 2025](../specs/04-ecmascript-runtime.md),
particularly the lexical grammar, primary and arithmetic expressions,
expression statements, the Script goal and Number operations. The console
binding and file protocol are host choices. The parser's correspondence
to the complete specification, broader Test262 coverage, native code
generation and the operating system remain outside the checked examples.
