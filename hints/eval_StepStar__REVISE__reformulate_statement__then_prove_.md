INFORMAL PROOF:

## Status: COUNTEREXAMPLE VERIFIED — no correct reformulation exists without modifying `Step`

## Counterexample

Two verified counterexamples exist in `Problem.lean`, proving the theorem statement is false.

### Counterexample 1: `cex_eval_StepStar_false` (original statement)

**Setup:**
- `CBase = ⟨Unit, Unit⟩`
- Factory `cex_F` with one 2-argument function `"add"` (no body, no concreteEval)
- Environment: `x ↦ .op () add (some int)`
- Expression: `.app () (.fvar () x none) (.const () (.intConst 1))`
- Fuel: `n = 2`

**Why it's false:**
- `eval 2 σ e` eta-expands the partial factory application (1 arg supplied, 2 needed), producing `.abs () "" none (.app () (.app () (.op () add (some int)) (.const () (.intConst 1))) (.bvar () 0))`
- `StepStar` can only reach `.app` expressions from the input (proved via `cex_reach_inv`)
- `substFvars` preserves the `.app` constructor (proved via `substFvars_app_is_app`)
- `.app.eraseMetadata ≠ .abs.eraseMetadata` (proved via `app_ne_abs_eraseMetadata`)

**Verified theorem:** `cex_eval_StepStar_false` — compiles without sorry.

### Counterexample 2: `c2_reformulation_false` (proposed reformulation without sm)

**Setup:**
- `C2Base = ⟨Unit, Unit⟩`
- Empty factory `c2_F = #[]`, empty environment `c2_σ.state = [[]]`
- Expression: `.app () (.abs () "" none (.bvar () 0)) (.fvar () y none)` where `y ∉ env`
- Fuel: `n = 1`

**Why it's false:**
- `eval 1 σ e` performs beta reduction (substituting `.fvar y` for bvar 0), producing `.fvar () y none`
- `Step.beta` requires `isCanonicalValue F (.fvar y)` which is `false` (fvar with no env binding is not canonical)
- No other `Step` rule applies (y ∉ env, empty factory, abs is closed)
- Only StepStar-reachable expression is the original `.app` (proved via `c2_only_refl`)
- `full_map` is empty, so `substFvars e' [] = e'`
- `.app.eraseMetadata ≠ .fvar.eraseMetadata`

**Verified theorem:** `c2_reformulation_false` — compiles without sorry.

## Root Causes (3 independent gaps between `eval` and `Step`)

1. **Eta-expansion gap**: `eval` calls `mkAbsOfArity` for partial factory applications. `Step` has no eta-expansion rule.
2. **Beta with non-canonical args**: `eval` performs beta reduction regardless of whether the argument is canonical. `Step.beta` requires `isCanonicalValue F v2`.
3. **Under-binder reduction**: `eval` substitutes fvars inside abs/quant bodies via `substFvarsFromState`. `Step` has no rule for reducing inside binders.

## Verified Counterexamples

### Counterexample 1 (original statement): `cex_eval_StepStar_false`
- Factory with 2-arg "add" function, env maps x to the add op
- Expression: `.app () (.fvar () x none) (.const () (.intConst 1))`
- `eval 2` eta-expands the partial factory application, producing `.abs`
- `StepStar` can only reach `.app` expressions (no eta-expansion rule in `Step`)
- `substFvars` preserves `.app` constructor
- `.app.eraseMetadata ≠ .abs.eraseMetadata`

### Counterexample 2 (proposed reformulation): `c2_reformulation_false`
- Empty factory, empty environment
- Expression: `.app () (.abs () "" none (.bvar () 0)) (.fvar () y none)` where y ∉ env
- `eval 1` performs beta reduction (substituting `.fvar y` for bvar 0), producing `.fvar () y none`
- `Step.beta` requires `isCanonicalValue F (.fvar y)` which is `false` (fvar is not canonical)
- No other `Step` rule applies (y ∉ env, empty factory, abs is closed)
- Only StepStar-reachable expression is the original `.app`
- `full_map` is empty (empty env), so `substFvars e' [] = e'`
- `.app.eraseMetadata ≠ .fvar.eraseMetadata`

## Root Causes (3 independent gaps between `eval` and `Step`)

1. **Eta-expansion gap**: `eval` calls `mkAbsOfArity` for partial factory applications. `Step` has no eta-expansion rule.

2. **Beta with non-canonical args**: `eval` performs beta reduction regardless of whether the argument is canonical. `Step.beta` requires `isCanonicalValue F v2`. Counterexample 2 demonstrates this.

3. **Under-binder reduction**: `eval` substitutes fvars inside abs/quant bodies via `substFvarsFromState`. `Step` has no rule for reducing inside binders. The `substFvars e' sm` in the conclusion was meant to bridge this gap, but it can't simulate beta reduction (substFvars replaces fvars, subst replaces bvars).

## Why the fix_plan.md reformulation fails

The proposed reformulation (drop `sm`, use `full_map`) fails for TWO reasons:

1. **n=0 base case**: `eval 0 σ e = e`. With `e' = e` (only StepStar-reachable), need `(substFvars e full_map).eraseMetadata = e.eraseMetadata`. False when `e` has fvars in the environment.

2. **Beta with non-canonical args** (Counterexample 2): Even with n=1, empty factory, empty env, `eval` does beta reduction that `Step` cannot replicate.

## What would be needed to fix

To make any version of `eval_StepStar` provable, `Step` needs at minimum:
1. Weaken `Step.beta` to not require canonical arguments (or add a separate eager-beta rule)
2. Add `Step.eta_expand` for partial factory applications
3. (Optional) Add under-binder reduction rules, OR keep `substFvars` in conclusion

Without these changes to `Step`, no reformulation of `eval_StepStar` is correct.
