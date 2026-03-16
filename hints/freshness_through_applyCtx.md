INFORMAL PROOF:

Goal: If all type-scheme variables in Γ are below n, and n ≤ m, then all type-scheme variables in S.applyCtx Γ are below m. (For both vars and ops fields of Ctx.)

Approach: Use `Subst.applyCtx_vars_find?` to relate lookups in `S.applyCtx Γ` back to lookups in `Γ`, then use `Subst.applyScheme_vars` to show the bound variables are unchanged by substitution, and finally weaken `α < n` to `α < m` via `n ≤ m`.

Steps:
1. Take arbitrary x, σ with `(S.applyCtx Γ).vars.find? x = some σ`.
2. By `Subst.applyCtx_vars_find?`, we have `(Γ.vars.find? x).map (S.applyScheme ·) = some σ`.
3. So there exists σ₀ with `Γ.vars.find? x = some σ₀` and `σ = S.applyScheme σ₀`.
4. By `Subst.applyScheme_vars`, `σ.vars = (S.applyScheme σ₀).vars = σ₀.vars`.
5. By the freshness hypothesis on Γ, `∀ α ∈ σ₀.vars, α < n`.
6. Substituting step 4 into step 5: `∀ α ∈ σ.vars, α < n`.
7. Since `n ≤ m`, conclude `∀ α ∈ σ.vars, α < m` by `Nat.lt_of_lt_of_le`.
8. For ops: identical reasoning — `applyCtx` applies `fmap (S.applyScheme ·)` to `Γ.ops` as well, so `Map.find?_fmap` gives the same decomposition, and `applyScheme_vars` preserves bound variables.

Key tactics likely needed: `simp [Subst.applyCtx_vars_find?, Subst.applyScheme_vars]`, `intro`, `obtain`, `omega` or `Nat.lt_of_lt_of_le`, `Option.map` case analysis.
