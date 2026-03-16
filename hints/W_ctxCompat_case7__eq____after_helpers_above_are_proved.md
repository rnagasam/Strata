INFORMAL PROOF:

Goal: In the `eq` case of `W_ctxCompat`, show that if `W Γ (Expr.eq e₁ e₂) n = .ok (S, ae, n')` then `ae.ctxCompat (S.applyCtx Γ)`.

Approach: The eq case has the same W structure as the app case — two recursive W calls followed by a unification — and `ctxCompat` for `eq` is a conjunction of ctxCompat for each sub-expression. Mirror the app (case5) proof exactly, noting that unlike app, the eq case does not allocate a fresh type variable, so the final counter `n'` equals the second call's counter directly.

Steps:
1. Destructure the monadic bind chain to extract `(S₁, ae₁, n₁)` from the first W call, `(S₂, ae₂, n')` from the second, and `S₃` from unification.
2. Obtain monotonicity bounds `n ≤ n₁` and `n₁ ≤ n'` via `W_mono`.
3. Propagate freshness through `freshness_applyCtx_vars/ops` for intermediate contexts.
4. Apply the induction hypotheses to get `ae₁.ctxCompat (S₁.applyCtx Γ)` and `ae₂.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ))`.
5. Lift `ae₁` through `S₂` then `S₃` using `ctxCompat_applyAExpr`, then collapse nested `applyCtx` via `ctxCompat_applyCtx_compose` and `Subst.compose_assoc`.
6. Lift `ae₂` through `S₃` similarly.
7. Combine both results into the conjunction.

Key tactics likely needed: `simp only [bind, Except.bind]`, `split`, `obtain`, `dsimp only`, `rw [Subst.compose_assoc]`, direct application of helper lemmas.

Key difference from app (case5): After `obtain ⟨rfl, rfl, rfl⟩`, the variable `n₂` is unified with `n'` (no `+ 1` offset), so all freshness arguments must use `n'` instead of `n₂`.
