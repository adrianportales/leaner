# lemmajs · ECMAScript on Lean 4

Build a standalone JavaScript runtime in Lean 4. A user should be able to run a
file from the command line. A proof author should be able to import the same
parser and execution rules into Lean and reason about that file.

1. [Runtime roadmap](09-roadmap.md) defines the architecture, milestones and evidence for each release.
2. [First work packages](10-first-work-packages.md) take a small script from source bytes to stdout and a checked theorem.
3. [ECMAScript semantics](04-ecmascript-runtime.md) inventories language behavior.
4. [Modules and hosts](05-modules-and-hosts.md) and [Test262](../test/test262/README.md) provide design material for later stages.
