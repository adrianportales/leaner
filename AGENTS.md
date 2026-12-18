# Repository instructions

## Commits

After completing a meaningful unit of work, verify the result and commit the related changes. This includes research, specifications, plans, and other documentation.

Review the staged diff before committing. Keep each commit focused, use a descriptive message, and leave unrelated changes untouched.

## Milestone work and recovery

Start with [the roadmap](specs/09-roadmap.md) and [work packages W01–W08](specs/10-first-work-packages.md).
M0 establishes a reproducible baseline. Passing a comparison or elaborating Lean
does not establish translation correctness. Preserve the existing compiler API
and distinguish skipped, blocked and failed checks from passes.

Read [the M0 checkpoint](docs/superpowers/plans/2026-12-16-m0.md) for baseline
evidence. For project capture, resume from [the M1 checkpoint](docs/superpowers/plans/2026-12-17-m1.md).
Use the W05 [snapshot contract](docs/snapshot.md) and W06 [project emit
guide](docs/project-emit.md) when working on W07. Keep project mode
separate from the compatibility adapter. Base runtime closure on actual
emitted JS, including helper requests. Compiler edges describe source resolution.
Record ownership, branch, verification commands, results, blockers and next
steps there as work progresses. Keep machine-local paths and build outputs out
of commits. Record evidence digests and identify the revision that was tested.

Parallelize independent tasks in separate Git worktrees under `.worktrees/`.
Use one branch per task and run commands from that checkout. The coordinator
updates the shared checkpoint and integrates reviewed commits. After an
interruption, inspect `git worktree list`, `git status` in each checkout and
`git log --all --oneline --decorate` before reassigning work. Preserve unfinished
edits and reuse existing commits. Re-run the relevant checks after integration.
