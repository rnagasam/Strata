INFORMAL PROOF:

Goal: If `W Γ e n = .ok (S, ae, n')`, then every free type variable α in `ae.tyOf` satisfies `n ≤ α`.

Approach: Structural induction on `W Γ e n` (via `fun_induction`). However, the lemma as currently stated (with no preconditions on Γ) is **false**. It requires an additional precondition about context free type variables, and likely needs to be proved simultaneously with `W_rangeDisjoint`.

## Why preconditions are needed

In the **fvar** case, `ae.tyOf` is `(σ.instantiate n).1` where `σ` is looked up from Γ. Instantiation replaces bound vars (`σ.vars`) with fresh vars `≥ n`, but leaves the scheme's free type vars (those in `σ.body.freeVars` but not in `σ.vars`) unchanged. These free vars could be `< n` without a precondition.

Concretely, in the **abs** case, W adds `.mono (Ty.var n)` to the context and recurses with counter `n+1`. The scheme `.mono (Ty.var n)` has free type var `{n}`. If the body is just `x`, the recursive call returns `ae₁.tyOf = Ty.var n`, and `n ≥ n+1` is false. So the IH cannot be applied to the recursive call with the same statement.

## Required precondition

Add: `∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α`

(i.e., all free type variables of schemes in Γ are ≥ n).

Even with this, the abs/quant cases break the IH because `.mono (Ty.var n)` introduces free var `n` but the recursive counter is `n+1`. The fix is to prove a **strengthened inductive property** simultaneously with range disjointness:

**(A)** `∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ`
**(B)** `∀ α < n, α ∉ Scheme.freeVarsCtx Γ → α ∉ substFreeVars S`

When the outer precondition `∀ α ∈ freeVarsCtx Γ, n ≤ α` holds, (A) collapses to the desired `∀ α ∈ ae.tyOf.freeVars, n ≤ α`.

## Steps (assuming strengthened IH with precondition)

1. **Case fvar x:** `ae.tyOf = (σ.instantiate n).1`. Free vars of the instantiated type are either fresh vars `n + i` (≥ n) or scheme free vars (∈ `σ.freeVars ⊆ freeVarsCtx Γ`). Both satisfy (A). S = Subst.id, so (B) is trivial.

2. **Case op f:** Identical to fvar, using `Γ.ops` instead of `Γ.vars`.

3. **Case const c:** `ae.tyOf` is `.bool` or `.int`, which have empty `freeVars`. Vacuously true.

4. **Case abs body:** `ae.tyOf = Ty.arrow (S₁.apply (Ty.var n)) ae₁.tyOf`.
   - Extended context: `Γ' = Γ.addVar x (.mono (Ty.var n))`, counter `n+1`.
   - `freeVarsCtx Γ' = freeVarsCtx Γ ∪ {n}`.
   - IH(A) gives: `∀ α ∈ ae₁.tyOf.freeVars, n+1 ≤ α ∨ α ∈ freeVarsCtx Γ'`, i.e., `n+1 ≤ α ∨ α ∈ freeVarsCtx Γ ∨ α = n`, which implies `n ≤ α ∨ α ∈ freeVarsCtx Γ`. ✓
   - For `S₁.apply (Ty.var n)`: by `vars_apply_subset_freeVars`, free vars ⊆ `{n} ∪ substFreeVars S₁`. By IH(B), for `α < n` with `α ∉ freeVarsCtx Γ'` (which holds when `α < n` and `α ∉ freeVarsCtx Γ`), `α ∉ substFreeVars S₁`. So all free vars are either `n` (≥ n ✓) or in `substFreeVars S₁` with value ≥ n or ∈ freeVarsCtx Γ. ✓

5. **Case app e₁ e₂:** `ae.tyOf` is the return type extracted from the unified arrow type. Free vars come from `S₃.apply (S₂.apply ae₁.tyOf)` (the arrow) and `S₃.apply ae₂.tyOf` (the argument). By IH on both recursive calls and `vars_apply_subset_freeVars`, free vars are bounded by the union of `ae₁.tyOf.freeVars`, `ae₂.tyOf.freeVars`, `substFreeVars S₂`, `substFreeVars S₃`, and `freeVarsCtx` of the respective contexts. The **unify disjointness** lemmas (`unify_rangeDisjoint`, `unify_domDisjoint`) are needed to show that `S₃`'s range doesn't introduce vars `< n`. Specifically: the inputs to unify have free vars ≥ n (by IH(A) + IH(B) on S₂), so `unify_rangeDisjoint` gives that `S₃`'s range has no vars `< n` outside `freeVarsCtx`. **This is where the sorry is needed** — it depends on the sorry'd `unify_rangeDisjoint`/`unify_domDisjoint` for the unifier.

6. **Case ite c t f:** Similar to app but with more composition. The condition is unified with `.bool` (no free vars), then the two branches are unified. Each unify step requires the disjointness lemmas to show the resulting substitutions don't introduce small vars. Same sorry dependency as case 5.

7. **Case eq e₁ e₂:** Same structure as app. Two recursive W calls, then unify. Needs unify disjointness.

8. **Case quant k body:** Similar to abs. Adds `.mono (Ty.var n)`, recurses with `n+1`, then unifies `ae₁.tyOf` with `.bool`. The unify step needs disjointness. `ae.tyOf = .bool`, which has no free vars, so the conclusion is vacuously true — but (B) still needs the unify disjointness for the composed substitution.

Key tactics likely needed: `fun_induction`, `simp`, `omega`, `vars_apply_subset_freeVars`, `unify_rangeDisjoint`, `unify_domDisjoint`, `List.mem_append`, `List.mem_flatMap`

## Summary of blockers

1. The lemma needs a precondition: `∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α`.
2. It should be proved via a strengthened IH (property (A) + (B) above) to handle the abs/quant cases where `.mono (Ty.var n)` is added to the context.
3. Cases 5–8 (app, ite, eq, quant) depend on `unify_domDisjoint` and `unify_rangeDisjoint` which are themselves sorry'd.
4. Alternatively, all three properties (`W_tyVarsBounded`, `W_rangeDisjoint`, `W_domDisjoint`) could be proved by a single mutual induction, eliminating the circular dependency.

## Counterexample

The lemma `W_tyVarsBounded` is **false** as stated (no preconditions on Γ).

**Concrete counterexample:**
- `Γ = ⟨[("x", ⟨[], Ty.var 0⟩)], []⟩` (context with `x ↦ mono (Ty.var 0)`)
- `e = .fvar "x"`
- `n = 1`

**Computation:**
- W looks up `x`, gets `⟨[], Ty.var 0⟩`
- `instantiate` with empty vars: `τ = Ty.var 0`, `n' = 1`
- Returns `.ok ([], .fvar (Ty.var 0) "x", 1)`
- `ae.tyOf = Ty.var 0`, `freeVars = [0]`
- But `1 ≤ 0` is false

**Verified in Lean:**
```lean
private theorem cex_W :
    W ⟨[("x", ⟨[], Ty.var 0⟩)], []⟩ (.fvar "x") 1 = .ok ([], .fvar (Ty.var 0) "x", 1) := by
  simp only [W, bind, Except.bind, Option.elim, Map.find?, Scheme.instantiate,
             List.mapIdx, Subst.id]
  simp (config := { decide := true })
  simp [List.mapIdx.go, Subst.apply, Map.find?]

example : ¬ (∀ (Γ : Ctx) (e : Expr) (n : Nat) (S : Subst) (ae : AExpr) (n' : Nat),
    W Γ e n = .ok (S, ae, n') → ∀ α ∈ ae.tyOf.freeVars, n ≤ α) := by
  intro h
  exact absurd (h _ _ _ _ _ _ cex_W 0 (by simp [Ty.freeVars])) (by omega)
```

**Required fix:** Add precondition `∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α` to the lemma statement. This also affects `W_rangeDisjoint` and `W_domDisjoint` which use `W_tyVarsBounded` — they are also false without this precondition (e.g., with the same Γ, `app (fvar f) (fvar x)` where `f ↦ mono (arrow (var 0) (var 0))` can produce a substitution with var 0 in its range).

## Verified Counterexample

The lemma `W_tyVarsBounded` is **false** as stated (no preconditions on Γ).

**Values:** `Γ = ⟨[("x", ⟨[], Ty.var 0⟩)], []⟩`, `e = .fvar "x"`, `n = 1`.

W returns `.ok ([], .fvar (Ty.var 0) "x", 1)`, so `ae.tyOf = Ty.var 0` with `freeVars = [0]`, but `1 ≤ 0` is false.

```lean
example : ¬ (∀ (Γ : Ctx) (e : Expr) (n : Nat) (S : Subst) (ae : AExpr) (n' : Nat),
    W Γ e n = .ok (S, ae, n') → ∀ α ∈ ae.tyOf.freeVars, n ≤ α) := by
  intro h
  have hw : W ⟨[("x", ⟨[], Ty.var 0⟩)], []⟩ (.fvar "x") 1 = .ok ([], .fvar (Ty.var 0) "x", 1) := by
    simp [W, bind, Except.bind, Option.elim, Map.find?, Scheme.instantiate, List.mapIdx,
          Subst.id, Subst.apply, List.mapIdx.go]
  have := h _ _ _ _ _ _ hw 0 (by simp [AExpr.tyOf, Ty.freeVars])
  omega
```

**Required fix:** Add precondition `∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α`.
