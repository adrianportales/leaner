# Test262 coverage

[tc39/test262](https://github.com/tc39/test262) lives at
[`vendor/test262`](../../vendor/test262/) as a Git submodule. The parent
commit selects the upstream version. The [driver](suite.py) reads the original
files and YAML metadata and requires a clean checkout matching that pin.
A normal runtime build does not need the suite.

The full run reads pinned Git blobs in a single batch. Metadata, the
parser probe and the shared harness use the same byte ranges in a
temporary file, including original line endings. Raw CLI executions
continue to use the files in the clean checkout.

## Reproduce the graph

From the repository root, use the pinned Lean toolchain, Make and Python 3.10+
with PyYAML. Install Python packages inside a virtual environment if needed.

```sh
git submodule update --init --depth 1 vendor/test262
python3 -m pip install PyYAML==6.0.2
make test262
```

![Recorded Test262 results](coverage.svg)

Open `coverage/test262/index.html` locally. Select a feature from the graph
in the feature filter, then narrow the results by exact Test262 tag, outcome,
parser diagnostic or search text. Each result links to the exact upstream file.
The same directory contains `coverage.svg`, `summary.json` and one record per
variant in `variants.jsonl`. Download the **test262-coverage** artifact from CI
to inspect another run.

## What counts

Following the pinned [interpretation rules](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/INTERPRETING.md),
the inventory includes every tracked JavaScript file under `test/` except
`_FIXTURE` dependencies. Each ordinary test gets sloppy and strict variants
unless the flags select one mode. Modules use a separate goal. Raw scripts
run once with unchanged bytes in a fresh lemma process.

The [graph and explorer](report.py) group variants by directory, feature
tags, flags and execution mode. For example, Object includes the Object
built-ins, object literals and tags such as `Object.is`. An async module
appears in both Async and Modules. Each variant counts once per matching
group and once overall. Other contains variants without a matching group.

| Report outcome | Interpretation |
|---|---|
| Pass | Silent normal completion or the expected exception in the expected phase. |
| Fail | Unexpected behavior or a runner error, including a timeout or crash. |
| Unsupported | Missing runtime, host or harness support, or a resource limit. |

The JSON files keep the original runner outcomes and reasons so that
regression checks can distinguish execution from missing prerequisites.

| Runner outcome | Interpretation |
|---|---|
| Passed | Silent normal completion, an expected raw parse SyntaxError or a matching runtime exception. |
| Unsupported | The executable rejected the syntax, output or budget. |
| Failed | Unexpected output, failure phase, exception or completion. |
| Blocked | A prerequisite such as a module loader, async support, an include or a host flag is missing. Only the first blocker is counted. |
| Error | Timeout, crash or unexpected process exit. |

### Shared Script harness

Raw scripts still run unchanged in individual CLI processes. For synchronous
sloppy and strict Scripts the [Lean harness](Harness.lean) creates a fresh environment
for every variant. It runs requested includes in metadata order and the
original test as separate scripts sharing global bindings and functions.
The process batches requests, discarding the environment after each test.
The runner and probe prepend `"use strict";` followed by LF only to the
strict test body. Includes keep their own directives. Each script has
the runtime's 4,096-byte and 8,192-step limits, including the inserted bytes.

The [upstream rules](https://github.com/tc39/test262/blob/61dc4de40b466df629a796773055b825e7a9e8fe/INTERPRETING.md#host-defined-functions)
allow native overrides. The driver checks the normalized SHA-256 digests of
`assert.js` and `sta.js` before using the supported bindings in place of
evaluating their JavaScript bodies. Direct statement calls support
`assert`, `assert.sameValue`, `assert.notSameValue`, `assert.compareArray`, `assert.throws`
and `$DONOTEVALUATE`. Arguments, including messages, run left to right.
Comparisons preserve NaN equality and the sign of zero. Array comparison
reads stored data elements by index, treats holes as `undefined` and
compares object elements by identity. Accessor elements and lengths
above 16,384 are unsupported by this comparison. A failed check throws a catchable
`Test262Error`. The native override omits its diagnostic text and tracks
its origin, so an uncaught assertion cannot satisfy a negative test.
Only a test's explicit `Test262Error` can match that runtime negative.
Errors in includes cannot satisfy a negative test.

`assert.throws` accepts a callable binding, a function expression or a
zero-parameter arrow. The runner invokes it
with no arguments and checks the exact constructor, including declared
functions, classes with explicit or default constructors and the native
`Test262Error` override. Class definitions, instance identity and field
updates persist across includes in one variant. Each new variant starts
with an empty class store. The runner keeps parsed class bodies from earlier
includes available to their functions. Repeated evaluation of a class
expression produces a fresh constructor and distinct private names.
Private methods and accessors share the declaring class's identity.
The harness compares method references by owner, key, static or instance
placement, public or private visibility and accessor kind. Detached
methods can be passed directly to `assert.throws`. Ordinary descriptors
and extensibility persist across includes in the same realm. The
[runtime guide](../../docs/runtime.md#property-descriptors-and-detached-calls)
describes the pinned suite's rule for adding new private elements to
non-extensible receivers and its difference from Node 24.
Built-ins include `Error`, `EvalError`, `RangeError`, `ReferenceError`,
`SyntaxError`, `TypeError` and `URIError`. A custom function named
`TypeError` has a different identity from the built-in. The script's own
handlers and finalizers run before an escaping throw reaches the assertion.
`assert.sameValue` compares constructed instances, arrays and plain objects
by identity across includes. Aliases share array mutations within a variant.
Each variant starts with fresh `Array.prototype` and `Array[Symbol.species]`
descriptors. Function expressions and closures use the same execution
path in the CLI and the harness. For `assert.throws`, a normal return or a different
error fails the assertion. An exception in the message argument occurs
before invocation.
Missing standard globals and unsupported operations cannot satisfy the assertion.

```js
let count = 0;
assert.throws(TypeError, () => {
  count += 1;
  const fixed = 3;
  fixed = 4;
});
assert.sameValue(count, 1);
```

Modules, async, non-raw parse negatives, unsupported host flags
and the full `$262` API remain outside this
subset. See `summary.json` for separate totals by mode and `variants.jsonl`
for individual blockers. The parser probe uses the ordinary CLI grammar,
so a host assertion can execute even when the probe reports unsupported.

The percentage is passed variants divided by all variants. A green CI result
means no detected regression within this scope.

[Probe.lean](Probe.lean) also feeds every non-module variant to the lemmajs parser,
including blocked ones. It prepends the required directive for strict variants.
The 4,096-byte input limit also applies to the probe.
This pass never evaluates a script and cannot award a conformance pass.

## Record progress

`make test262` checks the [reviewed history](history.json) and fails for
any lost pass, inventory drift on the same pin, runner error, unexpected
test failure or empty pass set. A local run leaves tracked reports unchanged.
To record a milestone, run `python3 test/test262/suite.py --record` after
building and testing the committed runtime. Review and commit `history.json`
and `coverage.svg`. The explorer compares saved counts and the current run
only on the same upstream pin.

To upgrade, fetch and check out a specific upstream commit in the submodule,
stage `vendor/test262`, review the inventory and record a new baseline. Keep
the new pin and report together. Prior pins retain their own history.

## Operation checks

Run `make operations` with Node 22 for this separate group.
The [notice](NOTICE.txt) covers existing reduced fixtures from Test262 revision `61dc4de40b466df629a796773055b825e7a9e8fe`.
These checks construct Lean inputs from digest-checked tables. They do not
count as passing complete JavaScript files.

- [BigInt](bigint-sources.json) covers 1,450 assertions from 22 files, including
  12 RangeErrors and 152 mixed Number comparisons.
- [Division](division.json) covers 23 checks in S11.5.2 T4, T8, T9 and T10
  with 32 observations including zero signs, grouping and reciprocals.
- [Conversions](conversions.json) covers 55 numeric rows from
  `harness/byteConversionValues.js` for Int32 and Uint32, plus a separate
  undefined row.

The tests require the Lean evaluator and kernel checks to succeed. Node supplies
additional reference observations for division and conversions.
