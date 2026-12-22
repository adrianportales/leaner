# Repository instructions

## Worktree lifecycle

1. At the start of every agent session, create a fresh worktree and a unique
   branch from the current local `main`. From the primary checkout, run
   `git worktree add -b codex/<task> .worktrees/<task> main` with a unique
   task name. A coordinator may create this worktree for a worker.
2. Repeat the full lifecycle for each new task in the same session, even
   if another task is still in progress. Start each from `main` and leave
   the earlier task in its own worktree. Parallelize independent tasks.
   Edit, build, test and commit in the assigned worktree. Keep
   build outputs separate between worktrees.
3. Verify and commit the task's changes using the commit rules below.
   If `main` has advanced, merge it into the task branch, resolve conflicts
   and verify the combined result. Preserve unrelated edits.
4. Finish every task by merging the reviewed commits back into local
   `main`. From the primary checkout on `main`, run
   `git merge --ff-only codex/<task>` and rerun the relevant checks.
   For parallel work, the coordinator handles integration and cleanup.
5. Remove completed task worktrees, including any left by earlier sessions.
   Confirm the worktree is inactive, its working tree is clean, and
   `git merge-base --is-ancestor codex/<task> main` succeeds. Check for
   ignored files that need preserving. From the primary checkout run
   `git worktree remove .worktrees/<task>` without force. Keep the primary
   checkout and any worktree with unfinished or unmerged work. If integration
   or verification is blocked, retain the worktree and report the blocker.

## Commits

After completing a meaningful unit of work, verify the result and commit the related changes. This includes research, specifications, plans, and other documentation.

Review the staged diff before committing. Keep each commit focused, use a descriptive message, and leave unrelated changes untouched.

## Milestone work and recovery

Start with [the roadmap](specs/09-roadmap.md) and [runtime work packages](specs/10-first-work-packages.md).
Resume from the [runtime checkpoint](docs/superpowers/plans/2026-12-22-runtime.md).
Use [Test262](test/test262/README.md) for language conformance and keep raw
script results separate from reduced operation checks and Lean proofs.
Distinguish skipped, blocked and failed checks from passes. Passing a
comparison or elaborating Lean does not establish specification correctness.
Record ownership, branch, verification commands, results, blockers and next
steps there as work progresses. Keep machine-local paths and build outputs out
of commits. Record evidence digests and identify the revision that was tested.

The coordinator updates the shared checkpoint in a task worktree. After an
interruption, inspect `git worktree list`, `git status` in each checkout and
`git log --all --oneline --decorate` before reassigning work. Preserve unfinished
edits and reuse existing commits.
