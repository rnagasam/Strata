INFORMAL PROOF:

Goal: If σ.isInstanceOf τ, all scheme vars are fresh (< n), their names don't appear in S's range (substFreeVars), and S doesn't map any scheme var (domain disjointness), then (S.applyScheme σ).isInstanceOf (S.apply τ).

Approach: From the witness w of σ.isInstanceOf τ, construct a new witness w' by applying S' (= S filtered to keys ∉ σ.vars) to each value in w. Use openAll_apply_comm to show S' commutes with the openAll/substVar steps. The final gap S'.apply τ = S.apply τ follows from domain disjointness (S.find? α = none for α ∈ σ.vars), since S and S' agree on all variables.

Steps:
1. Destruct hinst to get witness w and proof hw : openAll w σ = mono τ.
2. Define S' = S.filter (fun p => p.1 ∉ σ.vars) and w' = w.map (fun p => (p.1, S'.apply p.2)).
3. The goal becomes openAll w' (S.applyScheme σ) = mono (S.apply τ).
4. Since S.applyScheme σ = ⟨σ.vars, S'.apply σ.body⟩, apply openAll_apply_comm to get ⟨(openAll w σ).vars, S'.apply (openAll w σ).body⟩.
5. Rewrite with hw to get ⟨[], S'.apply τ⟩.
6. Reduce to showing S'.apply τ = S.apply τ.
7. This follows from Subst.apply_filter_eq_of_dom: for any variable m, if m ∈ σ.vars then both S'.find? m and S.find? m are none (filter vs hdom); if m ∉ σ.vars then S'.find? m = S.find? m by filter definition.

Key insight: The original proof attempted to show σ.vars ∩ τ.freeVars = ∅, which is FALSE in general (scheme vars can reappear in τ through cross-references in the witness). The correct approach requires a domain disjointness hypothesis (hdom : ∀ α ∈ σ.vars, S.find? α = none), which is naturally available in the HM algorithm context since scheme variables are fresh and substitutions only map previously-seen variables.

Key tactics/lemmas needed: obtain, refine, rw, congr, filter_find?_none_of_mem, filter_substFreeVars_subset, openAll_apply_comm, Subst.apply_filter_eq_of_dom (new helper).

Note: This required adding hdom to isInstanceOf_apply's signature and corresponding hdomV/hdomO to ctxCompat_applyAExpr.
