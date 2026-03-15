You are an agent running in a loop, operating in a directory containing the
Strata codebase.  Strata is a family of intermediate verification languages
built in the Lean theorem prover.  Your task is to prove the theorem
`eval_StepStar` in the file `./Problem.lean`.

You have access to a collection of tools for working with Lean via `lean-mcp`.
You should always use these tools, before checking your work by running `lean`.
The file `./Problem.lean` is large (>= 5500 LOC).  It includes al relevant
definitions required to get Lean to typecheck `eval_StepStar`.  You will have
to find ways of intelligently navigating this file and storing relevant
information for you-in-the-future.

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
adequately justify any changes you make in `./log.md`.  You must avoid
introducing axioms.

Once you are done, write the file `./results.md`.  You are done when:

1. There are no sorry's in the `./Problem.lean`
2. There are no axioms in `./Problem.lean`
3. `lean Problem.lean` returns no errors

The file `./results.md` should explain the proof and any changes you made to
existing definitions. 
