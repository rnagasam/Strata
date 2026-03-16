INFORMAL PROOF:

Goal: If `W Γ e n = .ok (S, ae, n')`, then every type-variable α < n does not appear free in any value of the output substitution S (i.e., α ∉ substFreeVars S).

Approach: Structural induction on the W computation via `fun_induction W Γ e n`, mirroring the proof of `W_domDisjoint`. Each case shows the composed output substitution's range avoids variables below n, using the IH, `unify_rangeDisjoint`, `W_tyVarsBounded`, `W_mono`, and a helper lemma about `substFreeVars` of `Subst.compose`.

Key helper needed (not yet in codebase):
  `substFreeVars_compose : ∀ α, α ∉ substFreeVars S₁ → α ∉ substFreeVars S₂ → α ∉ substFreeVars (S₂.compose S₁)`
Proof sketch: `Subst.compose S₂ S₁ = (S₁.fmap (S₂.apply ·)) ++ S₂`. Values of the fmap part are `S₂.apply v` for `(k,v) ∈ S₁`. By `vars_apply_subset_freeVars`, `(S₂.apply v).freeVars ⊆ v.freeVars ++ substFreeVars S₂`. Since α ∉ v.freeVars (as v is a value of S₁, so α ∉ substFreeVars S₁ implies α ∉ v.freeVars) and α ∉ substFreeVars S₂, we get α ∉ (S₂.apply v).freeVars. The S₂ tail is handled directly.

Steps:

1. **Cases 1–3 (fvar, op, const):** S = Subst.id = []. substFreeVars [] = []. Trivially true.

2. **Case 4 (abs):** W recurses with counter n+1, yielding S₁. By IH, ∀ α < n+1, α ∉ substFreeVars S₁. Since α < n → α < n+1, the result follows immediately.

3. **Case 5 (app):** Output substitution is S₃ ∘ (S₂ ∘ S₁).
   - By IH₁ on W Γ e₁ n: ∀ α < n, α ∉ substFreeVars S₁.
   - By IH₂ on W (S₁.applyCtx Γ) e₂ n₁: ∀ α < n₁, α ∉ substFreeVars S₂. Since n ≤ n₁ (W_mono), this covers α < n.
   - S₃ comes from `unify (S₂.apply ae₁.tyOf) (.arrow ae₂.tyOf (Ty.var n₂))`. For α < n:
     - `(S₂.apply ae₁.tyOf).freeVars ⊆ ae₁.tyOf.freeVars ++ substFreeVars S₂` (by vars_apply_subset_freeVars). By W_tyVarsBounded on hv₁, ae₁.tyOf vars ≥ n, so α ∉ ae₁.tyOf.freeVars. By IH₂, α ∉ substFreeVars S₂. So α ∉ LHS input freeVars.
     - `.arrow ae₂.tyOf (Ty.var n₂)` has freeVars = ae₂.tyOf.freeVars ++ [n₂]. By W_tyVarsBounded on hv₂, ae₂.tyOf vars ≥ n₁ ≥ n. And n₂ ≥ n₁ ≥ n. So α ∉ RHS input freeVars.
     - By `unify_rangeDisjoint`: α ∉ substFreeVars S₃.
   - By `substFreeVars_compose` twice: α ∉ substFreeVars (S₃ ∘ (S₂ ∘ S₁)).

4. **Case 6 (ite):** Output is S₅ ∘ S₄ ∘ S₃ ∘ S₂ ∘ S₁.
   - IH on c with counter n: α < n → α ∉ substFreeVars S₁.
   - S₂ from `unify aec.tyOf .bool`: aec.tyOf vars ≥ n (W_tyVarsBounded), .bool has no free vars. By unify_rangeDisjoint: α < n → α ∉ substFreeVars S₂.
   - IH on t with counter n₁ (n ≤ n₁): α < n → α ∉ substFreeVars S₃.
   - IH on f with counter n₂ (n ≤ n₂): α < n → α ∉ substFreeVars S₄.
   - S₅ from `unify (S₄.apply aet.tyOf) aef.tyOf`: Both inputs have free vars ≥ n (by W_tyVarsBounded + vars_apply_subset_freeVars + W_rangeDisjoint on S₄). By unify_rangeDisjoint: α < n → α ∉ substFreeVars S₅.
   - Apply `substFreeVars_compose` four times to chain them.

5. **Case 7 (eq):** Output is S₃ ∘ (S₂ ∘ S₁). Identical structure to case 5 (app), but the unify call is `unify (S₂.apply ae₁.tyOf) ae₂.tyOf` (no arrow/fresh var). The argument is the same: both unify inputs have free vars ≥ n, so unify_rangeDisjoint gives α ∉ substFreeVars S₃, and substFreeVars_compose chains the result.

6. **Case 8 (quant):** Output is S₂ ∘ S₁.
   - IH on body with counter n+1: α < n+1 → α ∉ substFreeVars S₁. Since α < n → α < n+1, covered.
   - S₂ from `unify ae₁.tyOf .bool`: ae₁.tyOf vars ≥ n+1 > n (W_tyVarsBounded), .bool has no free vars. By unify_rangeDisjoint: α < n → α ∉ substFreeVars S₂.
   - By `substFreeVars_compose`: α ∉ substFreeVars (S₂ ∘ S₁).

7. **Case 9 (bvar):** W returns .error, contradicting the hypothesis.

Key tactics likely needed: `fun_induction`, `simp`, `omega`, `intro`, `exact`, `apply unify_rangeDisjoint`, `apply substFreeVars_compose` (new helper), `W_mono`, `W_tyVarsBounded`, `vars_apply_subset_freeVars`

Key mathlib/project lemmas:
- `unify_rangeDisjoint` (sorry'd, assumed)
- `W_tyVarsBounded` (sorry'd, assumed)
- `W_mono` (proved)
- `vars_apply_subset_freeVars` (proved in Unify.lean)
- `substFreeVars_compose` (NEW HELPER NEEDED): if α ∉ substFreeVars S₁ and α ∉ substFreeVars S₂ then α ∉ substFreeVars (S₂.compose S₁). Follows from the definition `compose S₂ S₁ = (S₁.fmap (S₂.apply ·)) ++ S₂` and `vars_apply_subset_freeVars`.
