INFORMAL PROOF:

Goal: If `W Γ e n = .ok (S, ae, n')`, then for all `α < n`, `S.find? α = none`.
That is, W's output substitution only maps variables ≥ the input counter.

Approach: Structural induction on `W` via `fun_induction W Γ e n`, matching the
case split used in `W_mono`. For identity-substitution cases the result is trivial.
For recursive cases, each component substitution doesn't map α by IH or by
`unify_domDisjoint`, and the compose doesn't map α because compose preserves
domain-disjointness (via `Map.find?_append'` + `Map.find?_fmap'`).

Key auxiliary fact (used repeatedly for compose):
  If `S₁.find? α = none` and `S₂.find? α = none`, then `(S₂.compose S₁).find? α = none`.
  Proof: `compose S₂ S₁ = (S₁.fmap (S₂.apply ·)) ++ S₂`.
  By `Map.find?_fmap'`, `(S₁.fmap f).find? α = (S₁.find? α).map f = none`.
  By `Map.find?_append'`, `(A ++ B).find? α = (A.find? α).or (B.find? α) = none.or none = none`.

Steps:

1. **Case 1 (fvar):** S = Subst.id = []. `[].find? α = none` by definition of `Map.find?`.

2. **Case 2 (op):** Identical to fvar. S = Subst.id.

3. **Case 3 (const):** S = Subst.id. Same.

4. **Case 4 (abs):** W recurses with counter `n + 1`, yielding S₁. Output S = S₁.
   By IH: `∀ α < n + 1, S₁.find? α = none`. Since `α < n → α < n + 1`, done.

5. **Case 5 (app):** W yields S₁ (from e₁ at counter n), S₂ (from e₂ at counter n₁),
   S₃ (from `unify (S₂.apply ae₁.tyOf) (.arrow ae₂.tyOf (Ty.var n₂))`).
   Output S = S₃ ∘ (S₂ ∘ S₁). For α < n:
   - `S₁.find? α = none`: by IH₁.
   - `S₂.find? α = none`: by IH₂, since `α < n ≤ n₁` (W_mono).
   - `S₃.find? α = none`: by `unify_domDisjoint`, showing α not free in either input:
     - `.arrow ae₂.tyOf (Ty.var n₂)`: free vars are from ae₂.tyOf (≥ n₁ by W_tyVarsBounded)
       and {n₂} (≥ n₁ ≥ n). So α < n is not free.
     - `S₂.apply ae₁.tyOf`: by `vars_apply_subset_freeVars`, free vars ⊆
       `ae₁.tyOf.freeVars ++ substFreeVars S₂`. The first has vars ≥ n (W_tyVarsBounded),
       the second has no vars < n₁ (W_rangeDisjoint). Since α < n ≤ n₁, α not free.
   - Compose: by the auxiliary fact applied twice, `(S₃ ∘ (S₂ ∘ S₁)).find? α = none`.

6. **Case 6 (ite):** Output S = S₅ ∘ S₄ ∘ S₃ ∘ S₂ ∘ S₁. For α < n:
   - `S₁.find? α = none`: IH (W on c at counter n).
   - `S₂.find? α = none`: `unify_domDisjoint` on `(aec.tyOf, .bool)`.
     aec.tyOf vars ≥ n (W_tyVarsBounded); .bool has no free vars.
   - `S₃.find? α = none`: IH (W on t at counter n₁, α < n ≤ n₁).
   - `S₄.find? α = none`: IH (W on f at counter n₂, α < n ≤ n₁ ≤ n₂).
   - `S₅.find? α = none`: `unify_domDisjoint` on `(S₄.apply aet.tyOf, aef.tyOf)`.
     aef.tyOf vars ≥ n₂ ≥ n (W_tyVarsBounded). S₄.apply aet.tyOf: by
     `vars_apply_subset_freeVars`, vars ⊆ aet.tyOf.freeVars (≥ n₁) ∪ substFreeVars S₄
     (no vars < n₂ by W_rangeDisjoint). All ≥ n, so α not free.
   - Compose: auxiliary fact applied four times.

7. **Case 7 (eq):** Output S = S₃ ∘ (S₂ ∘ S₁). Identical structure to app (case 5),
   with unify input `(S₂.apply ae₁.tyOf, ae₂.tyOf)` instead of an arrow type.
   Same reasoning applies.

8. **Case 8 (quant):** Output S = S₂ ∘ S₁. For α < n:
   - `S₁.find? α = none`: IH (W recurses at counter n + 1, α < n < n + 1).
   - `S₂.find? α = none`: `unify_domDisjoint` on `(ae₁.tyOf, .bool)`.
     ae₁.tyOf vars ≥ n + 1 > n (W_tyVarsBounded); .bool has no free vars.
   - Compose: auxiliary fact.

9. **Case 9 (bvar):** W returns .error, contradicts hypothesis.

Key tactics likely needed: `fun_induction W Γ e n`, `simp [bind, Except.bind]`,
`split`, `Except.ok.injEq`, `Map.find?_append'`, `Map.find?_fmap'`, `Option.or`,
`Option.map`, `W_mono`, `W_tyVarsBounded`, `W_rangeDisjoint`,
`unify_domDisjoint`, `vars_apply_subset_freeVars`, `omega`.

Dependencies on other sorry'd lemmas: `W_tyVarsBounded`, `W_rangeDisjoint`,
`unify_domDisjoint` (all used in cases 5–8 for showing α not free in unify inputs).
