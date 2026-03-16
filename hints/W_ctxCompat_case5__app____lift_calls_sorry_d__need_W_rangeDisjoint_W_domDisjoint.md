INFORMAL PROOF:

Goal: In the `app` case of `W_ctxCompat`, fill the seven `sorry`s (`l₁`–`l₄`, `r₁`–`r₃`) that lift `ctxCompat` of sub-expressions through the substitutions `S₂` and `S₃`, then collapse nested `applyCtx` via composition.

Approach: Each sorry is an application of one of two existing helpers—`AExpr.ctxCompat_applyAExpr` (lift through a substitution) or `ctxCompat_applyCtx_compose` (collapse two nested `applyCtx` into one composed `applyCtx`). Both require that scheme-bound variables in the context are disjoint from the substitution's domain and range. These disjointness facts follow from two lemmas that must be proved first:

- **W_domDisjoint**: If `W Γ e n = .ok (S, ae, n')` and `α < n`, then `S.find? α = none`.
  (W only maps fresh variables ≥ n.)
- **W_rangeDisjoint**: If `W Γ e n = .ok (S, ae, n')` and `α < n`, then `α ∉ substFreeVars S`.
  (W's substitution range only mentions variables ≥ n.)

For `S₃` (from `unify`), analogous bounds are needed:

- **unify_domBounded**: If `unify s t = .ok S`, then dom(S) ⊆ s.freeVars ∪ t.freeVars.
- **unify_rangeBounded**: If `unify s t = .ok S`, then substFreeVars S ⊆ s.freeVars ∪ t.freeVars.

Combined with a **W_tyVarsBounded** lemma (all free vars in `ae.tyOf` and in `substFreeVars S` are < n'), these give: scheme-bound vars (< n) are disjoint from S₃'s domain and range, since the unified types' free vars are all ≥ n.

Steps:

1. **Prove W_domDisjoint** by structural induction on W (same `fun_induction` pattern as `W_mono`).
   - `fvar`/`op`/`const`: S = Subst.id, so `S.find? α = none` trivially.
   - `abs`: S = S₁ from recursive call with counter n+1; by IH, α < n+1 implies `S₁.find? α = none`, and α < n < n+1.
   - `app`: S = S₃ ∘ (S₂ ∘ S₁). Use `Map.find?_append'` on compose. Domain of compose is domain(S₁.fmap S₂∘S₃) ∪ domain(S₃∘S₂). By IH on hv₁, α < n ⟹ S₁.find? α = none. For S₂: by IH on hv₂ with counter n₁ ≥ n, α < n ⟹ S₂.find? α = none. For S₃: by unify_domBounded, dom(S₃) ⊆ freeVars of unified types, all ≥ n.
   - Other cases analogous.

2. **Prove W_rangeDisjoint** similarly by induction on W.
   - `fvar`/`op`/`const`: S = Subst.id, substFreeVars [] = [].
   - `abs`: by IH with counter n+1.
   - `app`: substFreeVars of compose ⊆ substFreeVars S₃ ∪ S₃-image of substFreeVars S₂ ∪ S₃∘S₂-image of substFreeVars S₁. By IH, substFreeVars S₁ has vars ≥ n, substFreeVars S₂ has vars ≥ n₁ ≥ n. By unify_rangeBounded, substFreeVars S₃ ⊆ freeVars of unified types ≥ n. Applying S₃ to vars ≥ n yields vars ≥ n (by unify_rangeBounded again).

3. **Prove unify_domBounded / unify_rangeBounded** from the existing `substBounded` property of `ValidSubst`. The `substBounded` already says `substFreeVars newS ⊆ Constraints.vars cs ++ substFreeVars oldS`. Since `unify` starts with `Subst.id` (empty range), `substFreeVars S ⊆ Constraints.vars [(s,t)] = s.freeVars ∪ t.freeVars`. Domain boundedness follows from the structure of `unifyOne` (only maps variables appearing in the constraint).

4. **Fill l₁**: Apply `AExpr.ctxCompat_applyAExpr S₂ ae₁ (S₁.applyCtx Γ) n₁` to `ih_r₁`.
   - Freshness: `hfV₁`, `hfO₁` (scheme vars < n₁).
   - Range disjointness: W_rangeDisjoint on hv₂ gives ∀ α < n₁, α ∉ substFreeVars S₂.
   - Domain disjointness: W_domDisjoint on hv₂ gives ∀ α < n₁, S₂.find? α = none.

5. **Fill l₂**: Apply `AExpr.ctxCompat_applyAExpr S₃ (S₂.applyAExpr ae₁) (S₂.applyCtx (S₁.applyCtx Γ)) n₂` to `l₁`.
   - Freshness: `hfV₂`, `hfO₂` (scheme vars < n₂).
   - Range/domain disjointness for S₃: from unify_domBounded/unify_rangeBounded + the fact that unified types' free vars are all ≥ n (hence ≥ n, so disjoint from scheme vars < n ≤ n₂).

6. **Fill l₃**: Apply `ctxCompat_applyCtx_compose (S₃.applyAExpr (S₂.applyAExpr ae₁)) S₃ S₂ (S₁.applyCtx Γ)` to `l₂`.
   - Domain/range disjointness of S₂ w.r.t. S₁.applyCtx Γ: same as step 4.

7. **Fill l₄**: Apply `ctxCompat_applyCtx_compose ... (S₃.compose S₂) S₁ Γ` to `l₃`.
   - Domain/range disjointness of S₁ w.r.t. Γ: W_domDisjoint/W_rangeDisjoint on hv₁ with scheme vars < n.

8. **Fill r₁**: Apply `AExpr.ctxCompat_applyAExpr S₃ ae₂ (S₂.applyCtx (S₁.applyCtx Γ)) n₂` to `ih_r₂`. Same disjointness as step 5.

9. **Fill r₂**: Apply `ctxCompat_applyCtx_compose ... S₃ S₂ (S₁.applyCtx Γ)` to `r₁`. Same as step 6.

10. **Fill r₃**: Apply `ctxCompat_applyCtx_compose ... (S₃.compose S₂) S₁ Γ` to `r₂`. Same as step 7.

Key tactics likely needed:
- `exact AExpr.ctxCompat_applyAExpr S ae Γ n ...` for lifting steps
- `exact ctxCompat_applyCtx_compose ae S₂ S₁ Γ ...` for composition collapse steps
- `fun_induction W Γ e n` for proving W_domDisjoint and W_rangeDisjoint
- `omega` for freshness arithmetic (α < n ≤ n₁ ≤ n₂)
- The existing `W_mono` for counter monotonicity
- `freshness_applyCtx_vars` / `freshness_applyCtx_ops` for propagating freshness through applyCtx

Key missing lemmas to prove first:
- `W_domDisjoint` (W's substitution domain ⊆ [n, n'))
- `W_rangeDisjoint` (W's substitution range free vars ⊆ [n, n'))
- `unify_domBounded` (unify's domain ⊆ input free vars; derivable from `substBounded`)
- `unify_rangeBounded` (unify's range ⊆ input free vars; follows from `substBounded` with `Subst.id`)
- `W_tyVarsBounded` (free vars in ae.tyOf are < n'; needed to bound the unify inputs)
