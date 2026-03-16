INFORMAL PROOF:

Goal: Revise `AExpr.ctxCompat_applyAExpr` to add freshness preconditions and prove it, using a new helper `Scheme.isInstanceOf_apply`.

Approach: The current lemma is too strong (no freshness assumption). We add `(hfreshV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)` and `(hfreshO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)`. The key new helper `Scheme.isInstanceOf_apply` lifts `isInstanceOf` through substitution when scheme-bound vars are fresh.

## Helper: `Scheme.isInstanceOf_apply`

Statement: `σ.isInstanceOf τ → (∀ α ∈ σ.vars, α < n) → (S.applyScheme σ).isInstanceOf (S.apply τ)`

Steps:
1. Unfold `isInstanceOf`: we have witness `w` with `σ.openAll w = Scheme.mono τ`.
2. `S.applyScheme σ` filters S to `S' = S.filter (v ∉ σ.vars)`, giving `⟨σ.vars, S'.apply σ.body⟩`.
3. Construct witness `w' = w.map (fun (α, t) => (α, S.apply t))` — apply S to each replacement type.
4. Claim: `(S.applyScheme σ).openAll w' = Scheme.mono (S.apply τ)`.
5. Key insight: `openAll w` substitutes bound vars in `σ.body` one by one. After filtering, `S'` only touches free vars (not in `σ.vars`). The operations commute: applying `S'` to the body then opening with `S`-applied types gives the same result as opening first then applying full `S`. Freshness (`α < n`) ensures the bound vars of σ don't collide with anything in S's domain/range that matters.
6. More precisely: since `(S.applyScheme σ).vars = σ.vars`, opening with `w'` removes the same bound vars and substitutes `S.apply t` for each `α`. The filtered `S'` has already been applied to the body, and since `S'` doesn't touch bound vars, the two operations commute to yield `S.apply τ`.

Key tactics: unfold `isInstanceOf`, use `Exists.intro` with mapped witness, induction on `w`/`σ.vars`, `simp [Scheme.open, Subst.applyScheme]`, commutativity of `substVar` with `Subst.apply` when vars are disjoint.

## Main lemma: `AExpr.ctxCompat_applyAExpr` (revised)

New signature:
```
theorem AExpr.ctxCompat_applyAExpr (S : Subst) (ae : AExpr) (Γ : Ctx) (n : Nat)
    (hfreshV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (h : ae.ctxCompat Γ) :
    (S.applyAExpr ae).ctxCompat (S.applyCtx Γ)
```

Steps:
1. Induction on `ae`.
2. `bvar`: trivial.
3. `fvar t x`: From `h` get `⟨σ, hfind, hinst⟩`. In `S.applyCtx Γ`, `find? x = some (S.applyScheme σ)`. Need `(S.applyScheme σ).isInstanceOf (S.apply t)`. Apply `isInstanceOf_apply` with `hinst` and `hfreshV x σ hfind`.
4. `op t f`: Symmetric to `fvar`, using `hfreshO`.
5. `const`: trivial.
6. `app`, `ite`, `eq`: structural, apply IH to each subexpression (pass same freshness).
7. `abs`, `quant`: structural, IH on body (same Γ, same freshness).

Key tactics: `simp [AExpr.ctxCompat, Subst.applyAExpr]`, `exact isInstanceOf_apply`, structural decomposition.

## Update to `W_ctxCompat` case 8

In case 8 (quant), the call `AExpr.ctxCompat_applyAExpr S₂ ae₁ _ ih_result` must now pass freshness. We need:
- Freshness of `(S₁.applyCtx (Γ.addVar x (.mono (Ty.var n)))).vars` at level `n₁`.
- Use `freshness_applyCtx_vars S₁ _ (n+1) n₁ (W_mono hv₁) hfreshVars'` and similarly for ops.
- `hfreshVars'` already establishes freshness at `n+1` for `Γ.addVar x (.mono (Ty.var n))`.
- `W_mono hv₁` gives `n+1 ≤ n₁`.

Key tactics: `exact freshness_applyCtx_vars S₁ _ _ _ (W_mono hv₁) hfreshVars'`, similarly for ops.
