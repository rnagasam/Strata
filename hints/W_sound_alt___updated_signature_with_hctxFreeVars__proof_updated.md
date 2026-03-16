INFORMAL PROOF:

Goal: If `W Γ e n = .ok (S, ae, n')` with freshness hypotheses on Γ's scheme vars (all bound vars < n) and a lower bound on Γ's free type vars (all ≥ n), then `ae.erase = e` and `HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf)`.

Approach: Compose three previously established results — erasure correctness, annotated well-typedness, and context compatibility — to bridge from the annotated typing judgment to the unannotated one.

Steps:
1. From `W_erase h`, obtain `ae.erase = e`: the annotated expression produced by W erases back to the original expression.
2. From `W_well_typed h`, obtain `HasTypeA [] ae ae.tyOf`: the annotated expression is well-typed in the annotated type system (with no free variable context, since all free vars are resolved by W).
3. From `W_ctxCompat hfreshVars hfreshOps hctxFreeVars h`, obtain `ae.ctxCompat (S.applyCtx Γ)`: every free variable reference in `ae` is compatible with the substituted context. This uses the new `hctxFreeVars` hypothesis to ensure scheme-bound vars in Γ are disjoint from Γ's free type vars.
4. Apply `HasTypeA_implies_HasType ae ae.tyOf (S.applyCtx Γ)` to steps 2 and 3, yielding `HasType (S.applyCtx Γ) ae.erase (Scheme.mono ae.tyOf)`.
5. Rewrite `ae.erase` to `e` using step 1 to conclude both conjuncts.

Key tactics likely needed: `have` (to invoke the three helper lemmas), `exact ⟨_, _ ▸ _⟩` to close the conjunction.
