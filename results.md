# Results: Proof of `W_ctxCompat`

## Summary

The theorem `W_ctxCompat` in `Strata/Experiment/HM/Soundness.lean` has been fully proved. This theorem establishes that Algorithm W produces annotated expressions that are context-compatible with the inferred substitution applied to the typing context. It is a key lemma in the soundness proof of Hindley-Milner type inference.

The file contains no `sorry`'s and no custom axioms. The only external axioms used are:
- Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
- `HM.unify_sound` and `HM.unify_vars` (pre-existing axioms about the unifier, in `Unify.lean`)

## Theorem Statement

```
theorem W_ctxCompat
    {m : Nat}
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m)
    (hfreshVarsAll : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < m)
    (hfreshOpsAll : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < m)
    (hbodyFresh : Γ.bodyFresh m)
    (hm : m ≤ n)
    (hnodupVars : ∀ x σ, Γ.vars.find? x = some σ → σ.vars.Nodup)
    (hnodupOps : ∀ f σ, Γ.ops.find? f = some σ → σ.vars.Nodup)
    (h : W Γ e n = .ok (S, ae, n')) :
    ae.ctxCompat (S.applyCtx Γ)
```

## Proof Structure

The proof proceeds by `fun_induction` on `W Γ e n`, handling 9 cases corresponding to the expression constructors.

### Simple cases (1-4)
- **case1 (fvar)**: Uses `Scheme.instantiate_isInstanceOf` to show the instantiated scheme is an instance of itself.
- **case2 (op)**: Analogous to fvar for operator lookups.
- **case3 (const)**: Trivial — constants have no context requirements.
- **case4 (abs)**: Extends the context with a fresh type variable, applies the IH, then uses `ctxCompat_varClose_addVar` to close the variable.

### Compound cases (5-8)
These follow a uniform pattern:

1. **Decompose** the monadic bind chain to extract intermediate substitutions (S₁, S₂, ...) and sub-results.
2. **Establish freshness**: Use `W_freshFrom` to get `S_i.freshFrom m` and `freshFrom_unify` for unification substitutions.
3. **Compose substitutions**: Use `freshFrom_compose` to build freshness for composed substitutions.
4. **Propagate context properties**: Use `bodyFresh_applyCtx`, `freshVarsAll_applyCtx`, `applyCtx_fresh_vars/ops`, and `applyCtx_nodup_vars/ops` to propagate invariants through context applications.
5. **Apply IHs**: Call induction hypotheses with all propagated conditions.
6. **Rewrite contexts**: Use `applyCtx_compose_of_noCapture` to decompose `(S₂ ∘ S₁).applyCtx Γ` into `S₂.applyCtx (S₁.applyCtx Γ)`.
7. **Lift compatibility**: Use `ctxCompat_applyAExpr` and `noCapture_of_applyCtx` to lift context compatibility through each substitution layer.

## Key Design Decision: Decoupled `m` Parameter

The original approach used the same `n` for both the fresh variable counter and the freshness threshold. This failed in the abs/quant cases because extending the context with `Ty.var n` and incrementing the counter to `n+1` breaks `bodyFresh (n+1)` (since `Ty.var n` has free variable `n < n+1`).

The fix introduces a separate parameter `m ≤ n` that serves as the freshness threshold. In the abs case, `m` stays fixed while the counter increments to `n+1`, preserving `bodyFresh m` since `Ty.var n` has free variable `n ≥ m`.

## Previously-Axiom Now Proved: `instantiate_freeVars_ge`

The theorem `instantiate_freeVars_ge` was previously declared as an axiom. It states that after instantiating a scheme (replacing bound type variables with fresh ones), all free variables in the result are ≥ m.

The proof uses three helper lemmas:
- `apply_freeVars_ge'`: A generalization of `apply_freeVars_ge` that only requires unmapped variables to satisfy the bound (mapped variables are handled via the substitution's range).
- `mapIdx_find_some`: Shows that the instantiation substitution maps every bound variable.
- `mapIdx_values_freeVars`: Shows that the range of the instantiation substitution consists of variables ≥ n.

## Helper Lemmas Added

| Lemma | Purpose |
|-------|---------|
| `apply_freeVars_ge'` | Generalized free var bound: only unmapped vars need ≥ m |
| `mapIdx_find_some` | Instantiation subst maps all bound vars |
| `mapIdx_values_freeVars` | Instantiation subst range has vars ≥ n |
| `freshVarsAll_applyCtx` | `List.Mem`-based freshness preserved by `applyCtx` |
| `freshVarsAll_addVar_mono` | `List.Mem`-based freshness preserved by `addVar` |
| `Map.mem_values_of_mem` | List pair membership implies values membership |
| `Ctx.maxBoundVar_freshAll_vars` | `List.Mem`-based freshness from `maxBoundVar` |
| `Ctx.maxBoundVar_freshAll_ops` | `List.Mem`-based freshness from `maxBoundVar` |

## Downstream Impact

The proof of `W_ctxCompat` feeds into `W_sound_aux` and ultimately `W_sound`, which establishes the full soundness of Algorithm W: if `W_infer Γ e = .ok (S, ae, n')`, then `ae.erase = e ∧ HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf)`.
