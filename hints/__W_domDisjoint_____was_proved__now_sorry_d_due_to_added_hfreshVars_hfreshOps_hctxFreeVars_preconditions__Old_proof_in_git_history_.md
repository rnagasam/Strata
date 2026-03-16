INFORMAL PROOF:

Goal: If W Γ e n = .ok (S, ae, n'), and all scheme variables in Γ are < n,
and all free type variables of Γ are ≥ n, then S does not map any variable α < n
(i.e., S.find? α = none for all α < n).

Approach: Prove a stronger private helper `W_domRangeDisjoint` that establishes
BOTH domain disjointness (S.find? α = none) and range disjointness (α ∉ substFreeVars S)
simultaneously, using a pointwise condition (α ∉ Scheme.freeVarsCtx Γ) instead of the
universal hctxFreeVars. This avoids the problem that hctxFreeVars cannot be satisfied
for recursive calls (e.g., in the abs case, adding .mono (Ty.var n) to the context
introduces n as a free var, violating hctxFreeVars for counter n+1).

Steps:
1. Prove helper lemmas:
   - `freeVarsCtx_addVar_notin`: if α ∉ freeVarsCtx Γ and α ∉ freeVars σ, then α ∉ freeVarsCtx (Γ.addVar x σ)
   - `applyScheme_freeVars_subset`: if α ∉ freeVars σ and α ∉ substFreeVars S, then α ∉ freeVars (S.applyScheme σ)
   - `freeVarsCtx_applyCtx_notin`: if α ∉ freeVarsCtx Γ and α ∉ substFreeVars S, then α ∉ freeVarsCtx (S.applyCtx Γ)

2. Prove `W_domRangeDisjoint` by fun_induction on W:
   - Base cases (fvar, op, const): S = Subst.id, trivially both conditions hold.
   - Abs case: S = S₁ from recursive call with counter n+1. Since α < n implies α ≠ n,
     we have α ∉ freeVars(.mono(.var n)), so α ∉ freeVarsCtx of the extended context.
     Apply IH with counter n+1.
   - App case: Chain through S₁ (IH), S₂ (IH on applyCtx'd context), S₃ (unify_domDisjoint).
     Use W_tyVarsBounded_weak to show α ∉ type free vars, and the range disjointness
     from previous steps to show α ∉ (S₂.apply ae₁.tyOf).freeVars via Ty.vars_apply_subset.
     Compose results using compose_find?_none and substFreeVars_compose.
   - Ite case: Similar chaining through 5 substitutions (S₁ from W, S₂ from unify,
     S₃ from W, S₄ from W, S₅ from unify).
   - Eq case: Similar to app.
   - Quant case: Similar to abs + unify.

3. Derive W_domDisjoint: given hctxFreeVars (∀ α ∈ freeVarsCtx Γ, n ≤ α) and α < n,
   conclude α ∉ freeVarsCtx Γ by contradiction, then apply W_domRangeDisjoint.

Key tactics likely needed: fun_induction, Or.elim, compose_find?_none, substFreeVars_compose,
unify_domDisjoint, unify_rangeDisjoint, W_tyVarsBounded_weak, Ty.vars_apply_subset,
freshness_applyCtx_vars/ops, W_mono
