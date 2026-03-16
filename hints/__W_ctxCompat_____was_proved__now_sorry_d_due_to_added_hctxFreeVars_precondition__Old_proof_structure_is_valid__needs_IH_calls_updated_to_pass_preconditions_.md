INFORMAL PROOF:

Goal: Prove `W_ctxCompat`: if `W Γ e n = .ok (S, ae, n')` and the context Γ satisfies freshness conditions (scheme vars < n, free type vars ≥ n), then `ae.ctxCompat (S.applyCtx Γ)`.

Approach: The `hctxFreeVars` precondition (∀ α ∈ freeVarsCtx Γ, n ≤ α) cannot propagate to abs/quant recursive calls because adding `(.mono (Ty.var n))` introduces `n` as a free var while the counter becomes `n+1`. Solution: prove an auxiliary `W_ctxCompat_aux` with a weaker pointwise condition that DOES propagate, then derive `W_ctxCompat` from it.

The auxiliary replaces `hctxFreeVars` with:
- `hdisjV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ`
- `hdisjO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ`

This propagates because: for abs/quant with Γ' = Γ.addVar x (.mono (Ty.var n)), scheme vars in Γ' are the same as Γ's (since .mono has empty vars), so α < n. Then α ≠ n (since α < n), so α ∉ {n}, and α ∉ freeVarsCtx Γ (from hdisjV), giving α ∉ freeVarsCtx Γ'.

Steps:

1. **Helper lemmas** (before the main theorem):
   - `disjV_applyCtx`: propagates hdisjV through `S.applyCtx Γ` using `W_domRangeDisjoint` and `freeVarsCtx_applyCtx_notin`
   - `disjO_applyCtx`: same for ops

2. **W_ctxCompat_aux** by `fun_induction W Γ e n generalizing S ae n'`:

   - **case1 (fvar)**: S = id, so `applyCtx_id`. Use `Scheme.instantiate_isInstanceOf` with `hfreshVars`.
   - **case2 (op)**: Same as fvar but for ops.
   - **case3 (const)**: Trivial (ctxCompat of .const is True).
   - **case4 (abs)**: Build hfV', hfO', hdV', hdO' for extended context. IH gives `ae₁.ctxCompat (S₁.applyCtx (Γ.addVar x (.mono (Ty.var n))))`. Rewrite with `applyCtx_addVar`, then apply `ctxCompat_varClose_addVar`.
   - **case5 (app)**: Most complex. Establish pointwise dom/range disjointness (hdr₁, hdr₂) via `W_domRangeDisjoint`. Show scheme vars ∉ unify inputs via `W_tyVarsBounded_weak` and `apply_freeVars_disjoint`. Lift ae₁ through S₂ (`ctxCompat_applyAExpr`), then S₃ (`ctxCompat_applyAExpr` with `unify_domDisjoint`/`unify_rangeDisjoint`). Compose via `ctxCompat_applyCtx_compose` twice (with `compose_assoc` rewrite). Same for ae₂.
   - **case6 (ite)**: Same pattern as app but with 5 substitutions (S₁ from W, S₂ from unify, S₃ from W, S₄ from W, S₅ from unify). Each lifting step follows the same template.
   - **case7 (eq)**: Same pattern as app. Unify inputs are `S₂.apply ae₁.tyOf` and `ae₂.tyOf`.
   - **case8 (quant)**: Same as abs, plus lifting through S₂ from unify (ae₁.tyOf, .bool).

3. **W_ctxCompat** wrapper: derives hdisjV/hdisjO from hfreshVars/hfreshOps + hctxFreeVars via contraposition (`α < n` and `α ∈ freeVarsCtx Γ` implies `n ≤ α`, contradiction).

Key tactics likely needed:
- `fun_induction W Γ e n generalizing S ae n'`
- `W_domRangeDisjoint` for pointwise dom/range disjointness
- `W_tyVarsBounded_weak` for bounding type free vars
- `apply_freeVars_disjoint` for bounding applied type free vars
- `unify_domDisjoint`/`unify_rangeDisjoint` for unify substitution disjointness
- `AExpr.ctxCompat_applyAExpr` for lifting through substitutions
- `ctxCompat_applyCtx_compose` for collapsing nested applyCtx
- `Subst.compose_assoc` for associativity of composition
- `freeVarsCtx_applyCtx_notin`/`freeVarsCtx_addVar_notin` for propagating disjointness
- `Subst.applyCtx_addVar` for rewriting in abs/quant cases
- `AExpr.ctxCompat_varClose_addVar` for the varClose step in abs/quant

DONE: W_ctxCompat
