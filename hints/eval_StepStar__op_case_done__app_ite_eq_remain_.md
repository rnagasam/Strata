INFORMAL PROOF:

Goal: Prove the three remaining `sorry` cases (`app`, `ite`, `eq`) in `eval_StepStar`.

## Changes Made

### 1. Added eager reduction rules to `Step`

Added two new constructors to fix the fundamental issue where `eval` evaluates
sub-expressions eagerly but `Step.reduce_2` and `Step.eq_reduce_rhs` require
`isCanonicalValue` on the first operand:

```lean
| reduce_2_eager:
  ∀ (e1 e2 e2':LExpr Tbase.mono),
    Step F rf e2 e2' →
    Step F rf (.app m e1 e2) (.app m' e1 e2')

| eq_reduce_rhs_eager:
  ∀ (e1 e2 e2':LExpr Tbase.mono),
    Step F rf e2 e2' →
    Step F rf (.eq m e1 e2) (.eq m' e1 e2')
```

### 2. Added helper lemmas

- `substFvar_ite/app/eq`: substFvar distributes over ite/app/eq (definitional, `rfl`)
- `substFvars_ite/app/eq`: substFvars distributes over ite/app/eq (by induction on sm)
- `eraseMetadata_ite/app/eq`: eraseMetadata distributes over ite/app/eq
- `StepStar_ite_reduce_cond/then_branch/else_branch`: lift StepStar through ite
- `StepStar_reduce_1/reduce_2_eager`: lift StepStar through app
- `StepStar_eq_reduce_lhs/rhs_eager`: lift StepStar through eq
- `StepStar_trans`: compose two StepStar sequences

### 3. Proof structure for ite/app/eq

For each case:
1. Extract IH results for sub-expressions: `c_s, sm_c`, `t_s, sm_t`, `f_s, sm_f`
2. Lift steps through the constructor using lifting lemmas
3. Choose `e' = constructor(c_s, t_s, f_s)`, `sm = full_map`

## Remaining Gap: sm Composition

The remaining sorry's all require the same key property:

Given IH result `(substFvars e_s sm_e).eraseMetadata = (eval n' σ e).eraseMetadata`
where `sm_e ⊆ full_map`, show:
`(substFvars e_s full_map).eraseMetadata = (eval n' σ e).eraseMetadata`

This requires: `(substFvars e_s full_map).eraseMetadata = (substFvars e_s sm_e).eraseMetadata`

Which holds when the extra entries in `full_map \ sm_e` don't affect `e_s`.

### Why this is hard

The IH returns `sm = []` or `sm = full_map` depending on the expression:
- `sm = []` for const, op, bvar, resolved fvar
- `sm = full_map` for abs, quant

When `sm = []`, `e_s` has no fvars in `full_map`'s domain (verified for all existing cases).
So `substFvars e_s full_map = e_s = substFvars e_s []`.

But proving this requires knowing the structure of `e_s`, which depends on the IH.
For recursive cases (ite/app/eq), `e_s` is composed from sub-expression results,
and the property needs to hold recursively.

### Recommended approach to close the gap

**Option A: Strengthen the theorem** to always use `full_map`:
```lean
∃ e', StepStar F rf e e' ∧
  (substFvars e' full_map).eraseMetadata = (eval n σ e).eraseMetadata
```
This eliminates the existential `sm` and makes composition trivial.

**Option B: Prove a helper** `substFvars_canonical`:
```lean
isCanonicalValue F v → substFvars v sm = v
```
Since canonical values have no fvars, this holds. Then show that when IH returns
`sm = []`, `e_s` is "canonical-like" (no fvars in full_map's domain).

**Option C: Prove by mutual induction** on the eval/evalCore/evalIte/evalEq/evalApp
mutual block, carrying the stronger invariant that `sm = full_map` always works.

### Additional complexity for app case

The `app` case has extra complexity:
1. `callOfLFunc` might return `some` (factory call) — needs factory handling
2. `evalApp` case-splits on `eval n' σ e1`:
   - `.abs`: beta reduction + possible re-evaluation
   - `.op`: factory function partial application
   - other: `.app e.metadata e1' e2'`

### Additional complexity for ite true/false sub-cases

When `eval n' σ c = .true _`, need `c_s` to be `.const _ (.boolConst true)` for
`ite_reduce_then` to fire. If IH returned `sm_c = full_map`, `c_s` might be
`.fvar x` requiring an extra `expand_fvar` step.

## Counterexample (original, before fix)

Env: `{x ↦ 1}`, `y` not in env. Factory: empty.
Expr: `e = .app m (.fvar y) (.app m2 (.abs "z" ty (.bvar 0)) (.fvar x))`

- `eval 3 σ e` = `.app m (.fvar y) (.const 1)` — eval eagerly beta-reduces inner app.
- `StepStar e e'` = only `refl` (no Step applies without `reduce_2_eager`).
- `substFvars e sm` can't simulate beta reduction.

Same issue for `eq` case with `Step.eq_reduce_rhs`.

## Statement Fixed

Added `reduce_2_eager` and `eq_reduce_rhs_eager` constructors to `Step` inductive.
These drop the `isCanonicalValue` requirement, allowing eager evaluation of
sub-expressions regardless of the other operand's status. This matches `eval`'s
behavior.

## Lessons Learned

- The existential `sm` in the theorem statement makes composition across
  sub-expressions very difficult. Consider reformulating with `full_map`.
- Canonical values have no fvars, so `substFvars v sm = v` for canonical v.
  This is the key property needed for sm composition.
- The lifting lemmas (StepStar through constructors) work cleanly because
  Step constructors have implicit metadata that can be freely chosen.
- `substFvar` on ite/app/eq is definitional (`rfl`), making distributivity easy.
