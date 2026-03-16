INFORMAL PROOF:

Goal: Fill in the `sorry` for `case6` (ite) of `W_tyVarsBounded_weak_aux`. Given `W Γ (.ite c t f) n = .ok (S, ae, n')` with fresh context hypotheses, prove:
  (A) ∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ
  (B) ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ substFreeVars S

where S = S₅ ∘ S₄ ∘ S₃ ∘ S₂ ∘ S₁ and ae.tyOf = S₅.apply aef.tyOf.

Approach: Follow the exact same pattern as case5 (app) but extended to 5 substitutions. The ite case of W produces:
  - (S₁, aec, n₁) ← W Γ c n
  - S₂ ← unify aec.tyOf .bool
  - (S₃, aet, n₂) ← W ((S₂∘S₁).applyCtx Γ) t n₁
  - (S₄, aef, n₃) ← W ((S₃∘S₂∘S₁).applyCtx Γ) f n₂
  - S₅ ← unify (S₄.apply aet.tyOf) aef.tyOf

Steps:

1. **Destructure h** using the standard 5-split pattern (same as case6 in W_domRangeDisjoint):
   ```
   simp only [bind, Except.bind] at h
   split at h <;> try contradiction  -- 5 times
   rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
   obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
   dsimp only at hvt hvf
   simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
   ```

2. **Obtain IH results** for each recursive W call:
   - `⟨ihA_c, ihB_c⟩ := ihc hfreshVars hfreshOps hvc` (W Γ c n)
   - For t: build freshness via `freshness_applyCtx_vars/ops (S₂.compose S₁) Γ n n₁ hmono₁ hfreshVars/Ops`, then `⟨ihA_t, ihB_t⟩ := iht _ _ _ hfV_t hfO_t hvt`
   - For f: build freshness via `freshness_applyCtx_vars/ops (S₃.compose (S₂.compose S₁)) Γ n n₂ (le_trans hmono₁ hmono₂) hfreshVars/Ops`, then `⟨ihA_f, ihB_f⟩ := ihf _ _ _ _ hfV_f hfO_f hvf`

3. **Monotonicity**: `hmono₁ := W_mono hvc` (n ≤ n₁), `hmono₂ := W_mono hvt` (n₁ ≤ n₂).

4. **Conversion helpers** (substFreeVars Sᵢ → n ≤ · ∨ · ∈ freeVarsCtx Γ):
   - **convB_c** (for S₁): By ihB_c contrapositive. If v < n and v ∉ freeVarsCtx Γ, ihB_c says v ∉ substFreeVars S₁. Contrapositive: if v ∈ substFreeVars S₁, then v ≥ n or v ∈ freeVarsCtx Γ.
   - **convB₂** (for S₂, from unify aec.tyOf .bool): If v < n and v ∉ freeVarsCtx Γ, then v ∉ aec.tyOf.freeVars (by ihA_c), so `unify_rangeDisjoint hS₂` gives v ∉ substFreeVars S₂.
   - **convB_t** (for S₃): If v < n and v ∉ freeVarsCtx Γ, then v ∉ substFreeVars (S₂∘S₁) (from convB_c + convB₂ + substFreeVars_compose), so v ∉ freeVarsCtx ((S₂∘S₁).applyCtx Γ) (by freeVarsCtx_applyCtx_notin). Since v < n ≤ n₁, ihB_t gives v ∉ substFreeVars S₃.
   - **convB_f** (for S₄): Same pattern one level deeper. v ∉ substFreeVars (S₃∘S₂∘S₁) and v ∉ freeVarsCtx ((S₃∘S₂∘S₁).applyCtx Γ). Since v < n ≤ n₂, ihB_f gives v ∉ substFreeVars S₄.

5. **Part (A)**: ae.tyOf = S₅.apply aef.tyOf (since AExpr.tyOf (.ite τ ..) = τ). For α ∈ (S₅.apply aef.tyOf).freeVars, use `apply_freeVars_disjoint S₅ aef.tyOf α`:
   - **Case α ∈ aef.tyOf.freeVars**: By ihA_f, either n₂ ≤ α (so n ≤ α) or α ∈ freeVarsCtx ((S₃∘S₂∘S₁).applyCtx Γ). The latter decomposes via `freeVarsCtx_applyCtx_or` to α ∈ freeVarsCtx Γ (done) or α ∈ substFreeVars (S₃∘S₂∘S₁). For the substFreeVars case, use by_cases + convB_c/convB₂/convB_t contrapositive.
   - **Case α ∈ substFreeVars S₅**: S₅ from `unify (S₄.apply aet.tyOf) aef.tyOf`. Use by_cases:
     - If α ∈ (S₄.apply aet.tyOf).freeVars: decompose via `apply_freeVars_disjoint S₄ aet.tyOf`:
       - α ∈ aet.tyOf.freeVars: by ihA_t, n₁ ≤ α (so n ≤ α) or α ∈ freeVarsCtx ((S₂∘S₁).applyCtx Γ), trace via freeVarsCtx_applyCtx_or + convB_c/convB₂.
       - α ∈ substFreeVars S₄: use convB_f contrapositive (by_cases).
     - If α ∈ aef.tyOf.freeVars: same as first case above.
     - If neither: contradiction with `unify_rangeDisjoint hS₅`.

6. **Part (B)**: Given α < n, α ∉ freeVarsCtx Γ, show α ∉ substFreeVars (S₅∘S₄∘S₃∘S₂∘S₁). This is structurally identical to case6 of `W_domRangeDisjoint`:
   - ihB_c gives α ∉ substFreeVars S₁
   - α ∉ aec.tyOf.freeVars (by ihA_c + bound), so `unify_rangeDisjoint hS₂` gives α ∉ substFreeVars S₂
   - `substFreeVars_compose S₁ S₂` gives α ∉ substFreeVars (S₂∘S₁)
   - `freeVarsCtx_applyCtx_notin` gives α ∉ freeVarsCtx ((S₂∘S₁).applyCtx Γ)
   - ihB_t gives α ∉ substFreeVars S₃ (using α < n₁ and context freshness)
   - `substFreeVars_compose (S₂∘S₁) S₃` gives α ∉ substFreeVars (S₃∘S₂∘S₁)
   - `freeVarsCtx_applyCtx_notin` gives α ∉ freeVarsCtx ((S₃∘S₂∘S₁).applyCtx Γ)
   - ihB_f gives α ∉ substFreeVars S₄ (using α < n₂ and context freshness)
   - `substFreeVars_compose (S₃∘S₂∘S₁) S₄` gives α ∉ substFreeVars (S₄∘S₃∘S₂∘S₁)
   - α ∉ aet.tyOf.freeVars (by W_tyVarsBounded_weak + bound)
   - α ∉ (S₄.apply aet.tyOf).freeVars (by Ty.vars_apply_subset: free vars come from aet.tyOf.freeVars or substFreeVars S₄, both excluded)
   - α ∉ aef.tyOf.freeVars (by W_tyVarsBounded_weak + bound)
   - `unify_rangeDisjoint hS₅` gives α ∉ substFreeVars S₅
   - `substFreeVars_compose (S₄∘S₃∘S₂∘S₁) S₅` gives the final result

Key tactics likely needed:
- `simp only [bind, Except.bind]` + 5× `split at h <;> try contradiction` for destructuring
- `apply_freeVars_disjoint`, `freeVarsCtx_applyCtx_or`, `freeVarsCtx_applyCtx_notin`
- `unify_rangeDisjoint`, `substFreeVars_compose`, `Ty.vars_apply_subset`
- `W_mono`, `W_tyVarsBounded_weak`, `freshness_applyCtx_vars/ops`
- `by_cases` for the conversion helpers and Part (A) case splits
- `omega` for arithmetic

Key insight: Part (B) is structurally identical to case6 of `W_domRangeDisjoint`. Part (A) follows the pattern of case5's Part (A) but with the simpler observation that ae.tyOf = S₅.apply aef.tyOf (no match/arrow decomposition needed, unlike the app case which requires `unify_sound` + `conv` to extract the result type from the arrow match).
