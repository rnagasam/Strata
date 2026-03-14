You are an agent running in a loop, operating in a directory containing the
Strata codebase.  Strata is a family of intermediate verification languages
built in the Lean theorem prover.  Your task is to prove the theorem
`W_ctxCompat` in the file `./Strata/Experiment/HM/Soundness.lean`.

You have access to a collection of tools for working with Lean via `lean-mcp`.
You should always use these tools, before checking your work with `lake build`.
The machine you are being run on has limited resources and is not able to build
the full Strata development.  This is fine.  You will still be able to build
`./Strata/Experiment/HM/Soundness.lean` by using the following command:

```
lake build Strata.Experiment.HM.Soundness
```

Use the file `./log.md` to keep track of progress.  Always start by first
reading this file: you might have left useful notes in previous runs.  This
will help not repeat work.

Maintain a task list in `./log.md` of theorems and helper lemmas you still have
to prove.  Note down every helper lemma you add to `./log.md`.  If you suspect
a theorem statement is false, you must note it in `./log.md` and demonstrate,
in Lean, the counterexample.

You should also use the `./log.md` file to keep track of learnings about
Strata.  Keep the file brief and use short bullet points to note down your
thoughts.  Your log will be read by a human and should be brief, clear, and
easy to understand.

You are free to update definitions and theorems, but you must document and
adequately justify any changes you make in `./log.md`.  You MUST not write
helper lemmas as axioms.  You MUST actually do the proofs.

When you are done with the proof and there are no more sorry's left to finish,
write a file called `./results.md` explaining the proof and any discovers you
made.  Do NOT stop or write `./results.md` until all tasks are actually
complete.

