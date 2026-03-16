INFORMAL PROOF:

Goal: If `W Γ e n = .ok (S, ae, n')` with all scheme-bound vars in Γ below n, then every free type variable α in `ae.tyOf` satisfies `n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ`.

Approach: By `fun_induction` on `W Γ e n`. The induction must prove a **strengthened** statement — both:
  (A) `∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ`
  (B) `∀ α ∈ substFreeVars S, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ`

Part (B) is needed because the abs case computes `ae.tyOf = Ty.arrow (S₁.apply (Ty.var n)) ae₁.tyOf`, and the free vars of `S₁.apply (Ty.var n)` include `substFreeVars S₁` (by `vars_apply_subset_freeVars`). Without (B) for the recursive call, we cannot bound these vars.

The lemma `W_tyVarsBounded_weak` is then the (A) projection of this stronger result.

Steps:

1. **Case fvar x** (S = Subst.id, ae = .fvar τ x, τ = (σ.instantiate n).1):
   - (A): `ae.tyOf = τ = S_inst.apply σ.body` where `S_inst = σ.vars.mapIdx (fun i α => (α, Ty.var (n + i)))`.
     By `Ty.vars_apply_subset`: if `v ∈ τ.freeVars`, either:
     - `v ∈ σ.body.freeVars` (left disjunct): At the leaf level, `S_inst.find? v = none`, so `v ∉ σ.vars`. Hence `v ∈ Scheme.freeVars σ`. Since σ is looked up from `Γ.vars`, `v ∈ Scheme.freeVarsCtx Γ`. ✓
     - `v ∈ τ'.freeVars` for some `(k, τ') ∈ S_inst` (right disjunct): `τ' = Ty.var (n + j)`, so `v = n + j ≥ n`. ✓
   - (B): `substFreeVars Subst.id = []`. Vacuous. ✓

   **Helper needed**: A lemma showing that for `v ∈ (σ.instantiate n).1.freeVars`, either `v ∈ Scheme.freeVars σ` or `n ≤ v`. This follows from `Ty.vars_apply_subset` plus the fact that `S_inst` maps exactly `σ.vars` to vars `≥ n`, and any `v ∈ σ.body.freeVars` surviving in the output must have `S_inst.find? v = none` (i.e., `v ∉ σ.vars`).

2. **Case op f**: Identical to fvar, using `Γ.ops` instead of `Γ.vars`.

3. **Case const c** (S = Subst.id, ae = .const c):
   - (A): `ae.tyOf` is `.bool` or `.int`, both with empty `freeVars`. Vacuous. ✓
   - (B): Vacuous (Subst.id). ✓

4. **Case abs body** (Γ' = Γ.addVar x (mono (Ty.var n)), counter n+1):
   - `ae.tyOf = Ty.arrow (S₁.apply (Ty.var n)) ae₁.tyOf`
   - `freeVarsCtx Γ' = freeVarsCtx Γ ∪ {n}` (since `Scheme.freeVars (mono (Ty.var n)) = {n}`).
   - Freshness for Γ': bound vars of `mono (Ty.var n)` are `[]`, so `hfreshVars'` holds with bound `n+1` (existing schemes have bound vars `< n < n+1`).

   **(A) — ae₁.tyOf.freeVars part**: By IH(A), `n+1 ≤ v ∨ v ∈ freeVarsCtx Γ'`.
     - If `n+1 ≤ v`: then `n ≤ v`. ✓
     - If `v ∈ freeVarsCtx Γ'`: either `v ∈ freeVarsCtx Γ` ✓ or `v = n` (from `mono (Ty.var n)`), and `n ≤ n`. ✓

   **(A) — (S₁.apply (Ty.var n)).freeVars part**: By `vars_apply_subset_freeVars`, `v ∈ {n} ∪ substFreeVars S₁`.
     - If `v = n`: `n ≤ n`. ✓
     - If `v ∈ substFreeVars S₁`: By IH(B), `n+1 ≤ v ∨ v ∈ freeVarsCtx Γ'`. Same case analysis as above. ✓

   **(B)**: S = S₁. By IH(B), `∀ v ∈ substFreeVars S₁, n+1 ≤ v ∨ v ∈ freeVarsCtx Γ'`. Same conversion: `n ≤ v ∨ v ∈ freeVarsCtx Γ`. ✓

5. **Case app e₁ e₂** (S = S₃ ∘ (S₂ ∘ S₁)):
   - By `unify_sound`: `fnTy = Ty.arrow (S₃.apply ae₂.tyOf) (S₃.apply (Ty.var n₂))`.
   - `ae.tyOf = S₃.apply (Ty.var n₂)` (by `AExpr.tyOf_app_arrow` after rewriting with `unify_sound`).

   **(A)**: By `vars_apply_subset_freeVars`, `v ∈ {n₂} ∪ substFreeVars S₃`.
     - `v = n₂`: `n₂ ≥ n₁ ≥ n` by `W_mono`. ✓
     - `v ∈ substFreeVars S₃`: By `unify_rangeDisjoint`, `substFreeVars S₃ ⊆ (S₂.apply ae₁.tyOf).freeVars ∪ (Ty.arrow ae₂.tyOf (Ty.var n₂)).freeVars` (contrapositively). Then:
       - Vars from `(S₂.apply ae₁.tyOf).freeVars`: by `vars_apply_subset_freeVars`, ⊆ `ae₁.tyOf.freeVars ∪ substFreeVars S₂`. By IH(A) on first call and IH(B) on second call (converting through `freeVarsCtx (S₁.applyCtx Γ)` → `freeVarsCtx Γ ∪ substFreeVars S₁` via `freeVarsCtx_applyCtx` analysis, then IH(B) on first call). ✓
       - Vars from `ae₂.tyOf.freeVars`: by IH(A) on second call, `n₁ ≤ v ∨ v ∈ freeVarsCtx (S₁.applyCtx Γ)`. Convert: `n ≤ v ∨ v ∈ freeVarsCtx Γ`. ✓
       - `v = n₂`: `n ≤ n₂`. ✓

   **(B)**: `substFreeVars (S₃ ∘ (S₂ ∘ S₁))`. By `vars_apply_subset_freeVars` on the composition structure, vars come from `substFreeVars S₁` (through S₂ then S₃), `substFreeVars S₂` (through S₃), and `substFreeVars S₃`. Each is bounded by IH(B) on the respective calls plus `unify_rangeDisjoint` for S₃, with the same `freeVarsCtx` conversion. ✓

   **Key conversion lemma**: `v ∈ freeVarsCtx (S.applyCtx Γ) → v ∈ freeVarsCtx Γ ∨ v ∈ substFreeVars S`. This follows from the definition of `applyScheme`: free vars of `S.applyScheme σ` are a subset of `Scheme.freeVars σ ∪ substFreeVars S` (the filter in `applyScheme` only restricts which vars of S are applied, but the range vars still come from S). The existing `applyScheme_freeVars_subset` and `freeVarsCtx_applyCtx_notin` helpers support this.

6. **Case ite c t f** (S = S₅ ∘ S₄ ∘ S₃ ∘ S₂ ∘ S₁):
   - `ae.tyOf = S₅.apply aef.tyOf` (from `AExpr.tyOf (.ite t _ _ _) = t`).
   - Similar to app but with more composition layers. By `vars_apply_subset_freeVars`, vars come from `aef.tyOf.freeVars` (bounded by IH(A) on third recursive call) and `substFreeVars S₅` (bounded by `unify_rangeDisjoint` on the final unify, whose inputs have vars bounded by IH on previous calls). Each layer of context `(S_k ∘ ... ∘ S₁).applyCtx Γ` is converted back to `freeVarsCtx Γ` using the conversion lemma and IH(B) on earlier calls. ✓

7. **Case eq e₁ e₂**:
   - `ae.tyOf = .bool` (from `AExpr.tyOf (.eq _ _ _) = .bool`). `freeVars = []`.
   - (A) is vacuous. ✓
   - (B): Same structure as app case for the composed substitution. ✓

8. **Case quant k body** (Γ' = Γ.addVar x (mono (Ty.var n)), counter n+1, S = S₂ ∘ S₁):
   - `ae.tyOf = .bool`. (A) is vacuous. ✓
   - (B): `substFreeVars (S₂ ∘ S₁)`. By IH(B) on recursive call (same as abs case for S₁) and `unify_rangeDisjoint` for S₂ (unifying `ae₁.tyOf` with `.bool`). Vars from S₁ are bounded by IH(B), vars from S₂ are bounded by `unify_rangeDisjoint` (inputs: `ae₁.tyOf` bounded by IH(A), `.bool` has no free vars). ✓

9. **Case bvar**: Contradiction (W returns error). ✓

Key tactics likely needed: `fun_induction`, `simp`, `omega`, `Ty.vars_apply_subset`, `vars_apply_subset_freeVars`, `unify_rangeDisjoint`, `W_mono`, `AExpr.tyOf_app_arrow`, `unify_sound`, `freeVarsCtx_addVar_notin`, `Ty.freeVars_arrow`, `List.mem_append`, `List.mem_flatMap`

Key helpers likely needed:
- `Scheme.instantiate_freeVars`: free vars of `(σ.instantiate n).1` are in `Scheme.freeVars σ ∪ {v | n ≤ v}`.
- Conversion: `v ∈ freeVarsCtx (S.applyCtx Γ) → v ∈ freeVarsCtx Γ ∨ v ∈ substFreeVars S` (follows from existing `freeVarsCtx_applyCtx_notin` by contrapositive).
- The strengthened induction proving (A) ∧ (B) simultaneously, with `W_tyVarsBounded_weak` as the (A) projection.

Implementation note: In Lean 4, prove a private helper `W_tyVarsBounded_weak_aux` returning the conjunction (A) ∧ (B), then define `W_tyVarsBounded_weak` as `(W_tyVarsBounded_weak_aux ...).1`.
