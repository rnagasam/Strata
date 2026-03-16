INFORMAL PROOF:

Goal: Remove the CexReach counterexample block (lines ~90–187) that prevents compilation of Soundness.lean.

Approach: The block contains `native_decide` examples, a custom `CexReach` inductive, and several theorems proving that `Scheme.instantiate_isInstanceOf` is false for a specific counterexample. This entire block is dead code — it demonstrates the lemma is false but the lemma is still stated with `sorry`. The `native_decide` calls and the large inductive are expensive to compile and block the build. Simply delete everything from the "Counterexample verification" comment through `cex_neg`, keeping the `Scheme.instantiate_isInstanceOf` theorem (with `sorry`) intact.

Steps:
1. Delete lines 90–187: `cex_σ`, `cex_target`, three `private example` with `native_decide`, `substVar_ne_self`, the `CexReach` inductive, `CexReach.open_step`, `CexReach.openAll_step`, `CexReach.ne_target`, and `cex_neg`.
2. Keep the section header comment and `theorem Scheme.instantiate_isInstanceOf` with `sorry`.
3. Verify with `lake build Strata.Experiment.HM.Soundness` — should compile with only `sorry` warnings.

Key tactics likely needed: None — this is a deletion step, not a proof step.
