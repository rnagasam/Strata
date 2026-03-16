# Fix Plan for W_ctxCompat

## Key design decision: freshness precondition

`Scheme.instantiate_isInstanceOf` is **false** as stated (verified counterexample in Soundness.lean via `native_decide`). The root cause: `instantiate` does parallel substitution via `Subst.apply`, but `isInstanceOf` uses sequential `openAll` (`foldl` of `Scheme.open` / `substVar`). When fresh vars `n, n+1, …` overlap with bound vars in `σ.vars`, a later `open` captures variables introduced by an earlier one.

**Fix**: add precondition `∀ α ∈ σ.vars, α < n`. This ensures fresh vars are disjoint from bound vars, making sequential and parallel substitution agree.

This propagates upward: `W_ctxCompat` needs a freshness precondition on the context (all bound var indices in all schemes in Γ are < n).

## Key design decision: range-disjointness preconditions

Both `Scheme.isInstanceOf_apply` and `ctxCompat_applyCtx_compose` are false without range-disjointness preconditions. The root cause in both cases: a substitution S can map a free variable to a type containing a bound variable of a scheme, causing variable capture. For example, if σ = ⟨[0], f(var 0, var 1)⟩ and S = [(1, var 0)], then S.applyScheme σ = ⟨[0], f(var 0, var 0)⟩ — the two distinct positions collapse.

**Fix**: add `∀ α ∈ σ.vars, α ∉ substFreeVars S` (bound vars don't appear in S's range). At call sites this holds because W's substitutions only use fresh vars ≥ n while bound vars in schemes are < n.

## Execution order

### Step 0: Remove CexReach block — DONE

### Step 1: Revise `Scheme.instantiate_isInstanceOf` signature — DONE

### Step 2: Revise `W_ctxCompat` signature and fix cases 1–4 — DONE

### Step 3: Prove prerequisite helpers — DONE (W_mono, freshness_applyCtx_vars/ops, applyScheme_vars)

### Step 4: Update `W_sound_alt` — DONE

### Step 5: Revise helper signatures with range-disjointness — DONE (signatures updated, proofs are sorry)

Added `hrange` to `isInstanceOf_apply`, `hrangeV`/`hrangeO` to `ctxCompat_applyAExpr`, and `hdomV`/`hdomO`/`hrangeV`/`hrangeO` to `ctxCompat_applyCtx_compose`. Counterexample block removed.

## Sorry items (dependency order)

- [x] **Step 0**: Remove CexReach block — compilation blocker
- [x] Scheme.instantiate_isInstanceOf — REVISE signature with `hfresh`, then prove
- [x] W_ctxCompat signature — REVISE with `hfreshVars`/`hfreshOps`
- [x] W_ctxCompat/case1 (fvar) — done
- [x] W_ctxCompat/case2 (op) — done
- [x] W_ctxCompat/case3 (const) — done
- [x] W_ctxCompat/case4 (abs) — done
- [x] **Subst.applyScheme_vars** — done (`rfl`)
- [x] **W_mono** — done
- [x] **freshness through applyCtx** — done
- [x] **Scheme.isInstanceOf_apply** — `σ.isInstanceOf τ → (∀ α ∈ σ.vars, α < n) → (∀ α ∈ σ.vars, α ∉ substFreeVars S) → (S.applyScheme σ).isInstanceOf (S.apply τ)`. Signature updated, proof is sorry. Proof sketch: from `openAll w σ = mono τ`, construct new witness `w'` by applying S' (= S filtered to keys ∉ σ.vars) to each value in `w`. Range-disjointness ensures S' commutes with `openAll`/`substVar` steps.
- [x] **ctxCompat_applyCtx_compose** — `ae.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)) → ae.ctxCompat ((S₂.compose S₁).applyCtx Γ)` with domain/range-disjointness preconditions on S₁ w.r.t. Γ's bound vars. Signature updated with `hdomV`/`hdomO`/`hrangeV`/`hrangeO`, proof complete. Proof: structural induction on ae; fvar/op cases use `Subst.applyScheme_compose_eq`.
- [x] **AExpr.ctxCompat_applyAExpr** — revised with freshness + range-disjointness preconditions (`hrangeV`/`hrangeO`). Proof complete (forwards to `isInstanceOf_apply`).
- [x] **W_domDisjoint** — was proved, now sorry'd due to added hfreshVars/hfreshOps/hctxFreeVars preconditions. Old proof in git history. # proved: delegates to W_domRangeDisjoint
- [x] **W_rangeDisjoint** — was proved, now sorry'd due to added preconditions. Old proof in git history. # proved: delegates to W_domRangeDisjoint .2
- [x] **W_tyVarsBounded** — FIXED: split into W_tyVarsBounded_weak (disjunctive: `n ≤ α ∨ α ∈ freeVarsCtx Γ`, sorry) and W_tyVarsBounded (strong, proved from weak + hctxFreeVars). Added hfreshVars/hfreshOps/hctxFreeVars preconditions. Cascading: W_rangeDisjoint, W_domDisjoint, W_ctxCompat, W_sound_alt all got hctxFreeVars added and are now sorry'd pending re-proof.
- [x] **W_tyVarsBounded_weak** — `∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ`. Proved via W_tyVarsBounded_weak_aux (strengthened induction). All cases done except ite (sorry). # ite case follows same pattern as app but with 5 substitutions
- [x] **W_tyVarsBounded_weak_aux/ite** — The ite case of the strengthened induction. Same pattern as app case but with 5 substitutions (S₁ from W on c, S₂ from unify, S₃ from W on t, S₄ from W on f, S₅ from unify). Part (A): ae.tyOf = S₅.apply aef.tyOf. Part (B): substFreeVars of composed subst.
- [x] **W_rangeDisjoint** — was proved, now sorry'd due to added hfreshVars/hfreshOps/hctxFreeVars preconditions. Old proof structure is valid; just needs IH calls updated. # proved: delegates to W_domRangeDisjoint .2
- [x] **W_domDisjoint** — was proved, now sorry'd due to added preconditions. Same as W_rangeDisjoint. # proved: delegates to W_domRangeDisjoint
- [x] **W_ctxCompat** — was proved, now sorry'd due to added hctxFreeVars precondition. Old proof structure is valid; needs IH calls updated to pass preconditions.
- [x] **unify_domDisjoint** — `unify s t = .ok S → α ∉ s.freeVars → α ∉ t.freeVars → S.find? α = none`. Proved.
- [x] **unify_rangeDisjoint** — `unify s t = .ok S → α ∉ s.freeVars → α ∉ t.freeVars → α ∉ substFreeVars S`. Proved using r.bounded from ValidSubst.
- [x] **Ty.freeVars_arrow** — `(Ty.arrow a b).freeVars = a.freeVars ++ b.freeVars`. Sorry'd simp lemma.
- [x] W_ctxCompat/case5 (app) — was proved, now sorry'd due to added hctxFreeVars precondition
- [x] W_ctxCompat/case6 (ite) — was proved, now sorry'd
- [x] W_ctxCompat/case7 (eq) — was proved, now sorry'd
- [x] W_ctxCompat/case8 (quant) — was proved, now sorry'd
- [x] W_sound_alt — updated signature with hctxFreeVars, proof updated

## Recommended attack order for remaining work

### Breaking the circular dependency via strengthened induction

`W_domRangeDisjoint` (line ~1065, proved) calls `W_tyVarsBounded_weak` as a lemma.
`W_tyVarsBounded_weak` (line 942, sorry) needs substFreeVars bounds from recursive W calls
(abs case: to bound free vars of `S₁.apply (Ty.var n)`; app/ite/eq cases: to bound free vars
of `S.apply t` via `substFreeVars`). Since `W_tyVarsBounded_weak` is declared BEFORE
`W_domRangeDisjoint`, it cannot call it.

**Solution**: Strengthen the induction to prove both (A) type-var boundedness and (B') range
disjointness simultaneously. The IH provides (B') for recursive calls, which (A) needs.
Once `W_tyVarsBounded_weak` is proved, `W_domRangeDisjoint` becomes sorry-free automatically
(it calls `W_tyVarsBounded_weak` as a non-recursive lemma).

**Do NOT delete or rewrite `W_domRangeDisjoint`** — its existing proof is correct and will
work once `W_tyVarsBounded_weak` is no longer sorry.

### Step A: Prove `W_tyVarsBounded_weak` via strengthened helper

Add a private helper right before `W_tyVarsBounded_weak` (around line 942):

```lean
private theorem W_tyVarsBounded_weak_aux
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (h : W Γ e n = .ok (S, ae, n')) :
    (∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ) ∧
    (∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ substFreeVars S) := by
  fun_induction W Γ e n generalizing S ae n' with ...
```

Part 1 = (A) = `W_tyVarsBounded_weak`.
Part 2 = (B') = range part of `W_domRangeDisjoint` (without domain disjointness).

Then redefine:
```lean
theorem W_tyVarsBounded_weak ... := (W_tyVarsBounded_weak_aux hfreshVars hfreshOps h).1
```

#### Proof sketch per case

**fvar/op**: (A) needs helper `instantiate_freeVars_bounded`: `∀ v ∈ (σ.instantiate n).1.freeVars, v ∈ Scheme.freeVars σ ∨ n ≤ v`. Follows from `Ty.vars_apply_subset` on the mapIdx substitution. (B') vacuous (S = Subst.id).

**const**: Both vacuous.

**abs**: (A) for ae₁.tyOf: IH.1 + freeVarsCtx Γ' → freeVarsCtx Γ ∪ {n} conversion.
(A) for S₁.apply (Ty.var n): `vars_apply_subset_freeVars` gives v ∈ {n} ∪ substFreeVars S₁; use IH.2 contrapositive for substFreeVars S₁.
(B'): IH.2 with α < n+1 and α ∉ freeVarsCtx Γ' (since α < n implies α ≠ n).

**app**: (A) for S₃.apply (Ty.var n₂): n₂ ≥ n by W_mono; substFreeVars S₃ bounded by `unify_rangeDisjoint` contrapositive → inputs bounded by IH.1 + IH.2.
(B'): `substFreeVars_compose` chains IH.2 on S₁, IH.2 on S₂ (with `freeVarsCtx_applyCtx_notin`), `unify_rangeDisjoint` on S₃.

**ite/eq/quant**: Same patterns as app/abs.

#### Required helper lemma

```lean
private theorem instantiate_freeVars_bounded (σ : Scheme) (n : Nat) :
    ∀ v ∈ (σ.instantiate n).1.freeVars, v ∈ Scheme.freeVars σ ∨ n ≤ v
```

### Step B: `W_ctxCompat` — re-prove with old structure

`W_rangeDisjoint` and `W_domDisjoint` are already proved (delegate to `W_domRangeDisjoint`).
Restore the fun_induction proof for `W_ctxCompat`. Cases 1–4 are mechanical. Cases 5–8 follow the
pattern from the old proof: chain `ctxCompat_applyAExpr` + `ctxCompat_applyCtx_compose`
using `W_domDisjoint`/`W_rangeDisjoint`/`W_tyVarsBounded` for preconditions.

### Dependency graph

```
W_tyVarsBounded_weak_aux (strengthened, by fun_induction)
  └──► W_tyVarsBounded_weak (.1)
         ├──► W_tyVarsBounded (already proved from weak + hctxFreeVars)
         └──► W_domRangeDisjoint (existing proof, calls W_tyVarsBounded_weak)
                ├──► W_domDisjoint (already proved, .1)
                └──► W_rangeDisjoint (already proved, .2)
                       └──► W_ctxCompat (Step B)
                              └──► W_sound_alt
```
