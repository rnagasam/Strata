INFORMAL PROOF:

Goal: In the `quant` case of `W_ctxCompat`, show that if `W Γ (.quant k body) n = .ok (acc, .quant k (acc.apply α) ((S₂.applyAExpr ae₁).varClose 0 x), n₁)` (where `acc = S₂.compose S₁`, `x = body.freshFor`, `α = Ty.var n`, `(S₁, ae₁, n₁) ← W (Γ.addVar x (.mono α)) (body.varOpen 0 x) (n+1)`, and `S₂ ← unify ae₁.tyOf .bool`), then `((S₂.applyAExpr ae₁).varClose 0 x).ctxCompat (acc.applyCtx Γ)`.

Approach: Follow the same pattern as the `abs` case (case4), but additionally lift through the unification substitution S₂ using a helper `ctxCompat_applyAExpr`.

Steps:
1. Destructure the `W` computation: `simp only [bind, Except.bind] at h`, split on the two bind results (the recursive call and the unify call), extract `(S₁, ae₁, n₁)` and `S₂`, then `obtain ⟨rfl, rfl, rfl⟩` from the final `.ok` injection.
2. Simplify the goal: `simp only [AExpr.ctxCompat]` reduces the goal to `((S₂.applyAExpr ae₁).varClose 0 x).ctxCompat ((S₂.compose S₁).applyCtx Γ)`.
3. Apply the inductive hypothesis: `ih hv₁` gives `ae₁.ctxCompat (S₁.applyCtx (Γ.addVar x (.mono (Ty.var n))))`.
4. Rewrite the context (same as abs): use `Subst.applyCtx_addVar` and `Subst.applyScheme_mono` to rewrite the IH result to `ae₁.ctxCompat ((S₁.applyCtx Γ).addVar x (.mono (S₁.apply (Ty.var n))))`.
5. Lift through S₂ (new compared to abs): apply a helper lemma `ctxCompat_applyAExpr` — if `ae.ctxCompat Γ` then `(S.applyAExpr ae).ctxCompat (S.applyCtx Γ)` — to obtain `(S₂.applyAExpr ae₁).ctxCompat (S₂.applyCtx ((S₁.applyCtx Γ).addVar x (.mono (S₁.apply (Ty.var n)))))`.
6. Rewrite the composed context: use `Subst.applyCtx_addVar` and `Subst.applyScheme_mono` again to get `(S₂.applyAExpr ae₁).ctxCompat ((S₂.applyCtx (S₁.applyCtx Γ)).addVar x (.mono (S₂.apply (S₁.apply (Ty.var n)))))`. Then use `applyCtx_compose` (i.e., `S₂.applyCtx (S₁.applyCtx Γ) = (S₂.compose S₁).applyCtx Γ`) and `Subst.apply_compose` to rewrite to `(S₂.applyAExpr ae₁).ctxCompat (((S₂.compose S₁).applyCtx Γ).addVar x (.mono ((S₂.compose S₁).apply (Ty.var n))))`.
7. Apply `ctxCompat_varClose_addVar`: this gives `((S₂.applyAExpr ae₁).varClose 0 x).ctxCompat ((S₂.compose S₁).applyCtx Γ)`, which is exactly the goal.

Key tactics likely needed: `simp only [bind, Except.bind]`, `split`, `obtain`, `rw [Subst.applyCtx_addVar, Subst.applyScheme_mono]`, `exact AExpr.ctxCompat_varClose_addVar`

Key helper lemmas needed:
- `ctxCompat_applyAExpr` (NEW — must be proved): if `ae.ctxCompat Γ` then `(S.applyAExpr ae).ctxCompat (S.applyCtx Γ)`. Proof by induction on `ae`. The `fvar` and `op` cases require `isInstanceOf_applySubst`: if `σ.isInstanceOf t` then `(S.applyScheme σ).isInstanceOf (S.apply t)`.
- `applyCtx_compose` (NEW — must be proved): `S₂.applyCtx (S₁.applyCtx Γ) = (S₂.compose S₁).applyCtx Γ`. Follows from `Map.fmap_fmap` and `Subst.apply_compose`.
- `Subst.applyCtx_addVar` (exists)
- `Subst.applyScheme_mono` (exists)
- `Subst.apply_compose` (exists)
- `AExpr.ctxCompat_varClose_addVar` (exists)
