INFORMAL PROOF:

Goal: Show that for any state σ, expression e, and fuel n, the eval result can be related to a StepStar-reachable expression e' via some substitution map sm (a sublist of the full environment map), such that substFvars e' sm erased equals eval n σ e erased.

Approach: This theorem is FALSE. A verified counterexample exists in the same file (`cex_eval_StepStar_false`).

Reason the theorem fails — eta-expansion gap:

1. `eval` in the `evalApp` case, when `e1'` is `.op fn _` and `fn` is a factory function, calls `mkAbsOfArity (lfunc.inputs.length - 1) (.app m e1' e2')`. This eta-expands a partial factory application into an `.abs` expression.

2. `Step` has NO corresponding eta-expansion rule. The only rules that apply to `.app` are `beta`, `reduce_1`, `reduce_2`, `reduce_2_eager`, `expand_fn`, and `eval_fn`. None of these produce an `.abs` from a partial factory application.

3. Concrete counterexample (verified, compiles without sorry):
   - Factory F has a 2-arg function "add" (no body, no concreteEval).
   - Environment: x ↦ .op () add (some int)
   - Expression e = .app () (.fvar () x none) (.const () (.intConst 1))
   - Fuel n = 2

4. `eval 2 σ e` returns `.abs () "" none (.app () (.app () (.op () add (some int)) (.const () (.intConst 1))) (.bvar () 0))` — an eta-expanded partial application.

5. `StepStar` from e can only reach:
   - e itself (`.app () (.fvar () x none) (.const () (.intConst 1))`)
   - `.app m (.op () add (some int)) (.const () (.intConst 1))` for some m
   Both are `.app` forms. This is proved by `cex_reachable_is_app`.

6. `substFvars` preserves the `.app` constructor (`substFvars_app_is_app`).

7. `eraseMetadata` preserves the top-level constructor, so `.app.eraseMetadata ≠ .abs.eraseMetadata` (`app_ne_abs_eraseMetadata`).

8. Therefore no `(e', sm)` pair can satisfy the conclusion.

Secondary issue — sm composition gap:
Even for cases where eta-expansion doesn't apply, the existential `sm` is problematic. The IH for sub-expressions (e.g., in ite/eq/app) yields different `sm` values, and there is no single `sm` that works for the composite expression.

To fix: Either add an eta-expansion rule to `Step`, or weaken the theorem to exclude partial factory applications, or change `eval` to not eta-expand.

Key tactics likely needed: N/A — theorem is false, cannot be proved.

## Session Analysis (2026-03-15)

The theorem remains false as stated. The verified counterexample `cex_eval_StepStar_false` compiles.

### Why the fix is not a single-sorry task

Fixing requires TWO structural changes:

1. **Add `eta_expand` to `Step`**: A new constructor like:
   ```lean
   | eta_expand:
     ∀ (e callee : LExpr Tbase.mono) args fn,
       F.callOfLFunc e (allowPartialApp := true) = .some (callee, args, fn) →
       args.length < fn.inputs.length →
       Step F rf e (LExpr.mkAbsOfArity (fn.inputs.length - args.length) e)
   ```
   This breaks all `cases` on `Step` (counterexample proofs, `cex_step_from_e`, `cex_step_from_stepped`, `cex_fvar_steps`, `cex_op_stuck`, `cex_const_stuck`).

2. **Drop existential `sm`**: Replace conclusion with:
   ```lean
   ∃ e', StepStar F rf e e' ∧
     (substFvars e' full_map).eraseMetadata = (eval n σ e).eraseMetadata
   ```
   where `full_map = σ.state.toSingleMap.map (fun (x, (_, v)) => (x, v))`.

Even with both fixes, the proof requires induction on `n` with ~10 cases (one per `eval` branch), each with sub-cases. This is a major soundness theorem, not a single-sorry fix.
