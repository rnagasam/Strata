INFORMAL PROOF:

Goal: In the fvar case of `W_ctxCompat`, given `W Γ (.fvar x) n = .ok (S, ae, n')`,
show `ae.ctxCompat (S.applyCtx Γ)`.

Approach: Simplify the W computation to extract `S = Subst.id` and `ae = .fvar τ x`
where `τ = (σ.instantiate n).1` for the looked-up scheme `σ`. Then use `Subst.applyCtx_id`
to reduce the goal to `σ.isInstanceOf τ`, which follows from a new helper lemma
`Scheme.instantiate_isInstanceOf` (requires a freshness hypothesis on `W_ctxCompat`).

IMPORTANT — W_ctxCompat needs an additional freshness hypothesis:
  `hfresh : ∀ σ ∈ Γ.vars.values ++ Γ.ops.values, ∀ α ∈ σ.vars, α < n`
(or an equivalent formulation). The README confirms this: "There will likely be an
additional condition we need on W_ctxCompat (something about the input context)."
Without freshness, `Scheme.instantiate_isInstanceOf` is false (counterexample:
σ = ⟨[5, 3], Ty.var 5⟩, n = 3 — parallel instantiate gives Ty.var 3 but no
sequential openAll can produce Scheme.mono (Ty.var 3) from this scheme).

Steps:

1. **Simplify the W computation.** Unfold `W` on `.fvar x`:
   ```
   simp only [bind, Except.bind] at h
   split at h <;> try contradiction
   rename_i σ hσ   -- hσ : Γ.vars.find? x = some σ (from Option.elim)
   simp only [Except.ok.injEq] at h
   obtain ⟨rfl, rfl, rfl⟩ := h
   ```
   After this, `S = Subst.id`, `ae = .fvar (σ.instantiate n).1 x`, `n' = (σ.instantiate n).2`.

2. **Simplify the goal.** The goal is:
   `(AExpr.fvar (σ.instantiate n).1 x).ctxCompat (Subst.id.applyCtx Γ)`
   Apply `Subst.applyCtx_id` to rewrite `Subst.id.applyCtx Γ` to `Γ`.
   Unfold `ctxCompat` for `fvar` to get:
   `∃ σ', Γ.vars.find? x = some σ' ∧ σ'.isInstanceOf (σ.instantiate n).1`
   ```
   simp [AExpr.ctxCompat, Subst.applyCtx_id]
   ```

3. **Provide the witness.** Use `σ` itself as the witness, with `hσ` for the lookup:
   ```
   exact ⟨σ, hσ, Scheme.instantiate_isInstanceOf σ n hfresh_σ⟩
   ```
   where `hfresh_σ : ∀ α ∈ σ.vars, α < n` is obtained from the freshness hypothesis
   on `W_ctxCompat` applied to `σ` (which is in `Γ.vars.values` by `hσ`).

Helper lemma needed (add to SoundnessLemmas.lean):

```
theorem Scheme.instantiate_isInstanceOf (σ : Scheme) (n : Nat)
    (hfresh : ∀ α ∈ σ.vars, α < n) :
    σ.isInstanceOf (σ.instantiate n).1
```

Proof sketch for `instantiate_isInstanceOf`:
- Witness: `σ.vars.mapIdx fun i α => (α, Ty.var (n + i))` (same subst as `instantiate`).
- Need: `σ.openAll witness = Scheme.mono (σ.instantiate n).1`, i.e., sequential
  `substVar` via `openAll` equals parallel `Subst.apply` via `instantiate`.
- By induction on `σ.vars`:
  - **Base** (`vars = []`): Both sides are `Scheme.mono σ.body`. Trivial.
  - **Step** (`vars = α :: rest`): `openAll` first does `Scheme.open α (Ty.var n)`,
    giving `⟨rest', body.substVar α (Ty.var n)⟩`. Then applies remaining opens.
    By IH (with counter `n + 1` and freshness for `rest`), the remaining opens
    produce the right result. The freshness condition `α < n` (and `∀ β ∈ rest, β < n`,
    hence `β < n ≤ n + i` for all fresh vars) ensures that later `substVar β` operations
    do not affect `Ty.var (n + i)` terms introduced by earlier opens, so sequential
    substitution agrees with parallel `Subst.apply`.
- The core sub-lemma needed: `substVar β τ (Ty.var k) = Ty.var k` when `β ≠ k`,
  which holds by definition of `substVar`. Since `β < n ≤ n + i = k`, we have `β ≠ k`.

Key tactics likely needed: simp, split, rename_i, obtain, exact, induction on List,
  unfold Scheme.instantiate/openAll/open/isInstanceOf, Subst.applyCtx_id
