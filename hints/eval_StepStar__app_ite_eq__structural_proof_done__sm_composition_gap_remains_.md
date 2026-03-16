INFORMAL PROOF:

Goal: Close the 4 remaining `sorry`s in `eval_StepStar` (app factory-call, app non-factory, ite, eq).

Approach: The structural stepping (StepStar lifting through constructors) is done.
All 4 sorry's reduce to the same gap: the IH gives per-sub-expression `(e_s, sm_s)`
pairs, but we need a single `sm` that works for the composite expression. The
recommended fix is to **reformulate the theorem to always use `full_map`**, eliminating
the existential `sm` entirely.

## Counterexample

The theorem `eval_StepStar` is **false** due to `eval`'s eta-expansion of partial
factory applications via `mkAbsOfArity` in `evalApp`, which has no corresponding
`Step` rule.

### Verified Lean code (in Problem.lean, section Counterexample)

All theorems compile without `sorry`.

**Setup:**
- `Tbase = ⟨Unit, Unit⟩`
- Factory `cex_F` with one 2-argument function "add" (`inputs.length = 2`, no body, no concreteEval)
- State `cex_σ`: maps `x ↦ .op () "add" (some int)`
- Expression `cex_e = .app () (.fvar () "x" none) (.const () (.intConst 1))`
- Fuel `n = 2`

**Key theorems:**

1. `cex_eval_is_abs` (via `native_decide`):
   `eval 2 cex_σ cex_e = .abs () "" none (.app () (.app () (.op () "add" (some int)) (.const () (.intConst 1))) (.bvar () 0))`
   — eval eta-expands the partial application `add 1` into `λ. (add 1) %0`

2. `cex_reachable_is_app`:
   `∀ e', StepStar cex_F cex_rf cex_e e' → ∃ m e1 e2, e' = .app m e1 e2`
   — from `.app () (.fvar ...) (.const ...)`, only `.app` forms are reachable via Step

3. `cex_eval_StepStar_false`:
   `¬ ∃ e' sm, StepStar ... ∧ sm.Sublist ... ∧ (substFvars e' sm).eraseMetadata = (eval 2 σ e).eraseMetadata`
   — combines (1), (2), `substFvars_app_is_app`, and `app_ne_abs_eraseMetadata`

**Why it fails:**
- `eval` returns `.abs` (eta-expansion of partial factory app)
- `StepStar` from the input only reaches `.app` forms (no Step rule for eta-expansion)
- `substFvars` preserves `.app` constructor
- `eraseMetadata` preserves constructor
- `.app ≠ .abs`

### Root cause
`evalApp` performs eta-expansion via `mkAbsOfArity` when `e1'` is `.op` and the
factory function has more inputs than supplied arguments. `Step` has no
corresponding rule, creating a fundamental gap between the small-step semantics
and the partial evaluator.

## Recommended fixes

1. **Add `Step.eta_expand` rule**: A new Step constructor that eta-expands partial
   factory applications, matching what `evalApp` does when `e1'` is `.op`.

2. **Drop existential `sm`**: Reformulate the theorem to always use `full_map`:
   ```lean
   ∃ e', StepStar F rf e e' ∧
     (substFvars e' full_map).eraseMetadata = (eval n σ e).eraseMetadata
   ```

3. **Handle fuel-0 base case**: The reformulated theorem's base case (`n = 0`)
   requires `(substFvars e full_map).eraseMetadata = e.eraseMetadata`, which is
   only true if `e` has no fvars in `full_map`'s domain. This needs either:
   - A hypothesis that `e` is closed, or
   - Choosing `e'` via StepStar to resolve fvars first (but then we need `n > 0`).

## Reformulated theorem statement

Replace:
```
∃ (e' : LExpr ...) (sm : Map ...),
  StepStar F rf e e' ∧
  sm.Sublist full_map ∧
  (substFvars e' sm).eraseMetadata = (eval n σ e).eraseMetadata
```
With:
```
∃ (e' : LExpr ...),
  StepStar F rf e e' ∧
  (substFvars e' full_map).eraseMetadata = (eval n σ e).eraseMetadata
```
where `full_map = σ.state.toSingleMap.map (fun (x, (_, v)) => (x, v))`.

This works because:
- When IH returned `sm = []`: `e_s` has no fvars in `full_map`'s domain (it's
  a stepped result with all reachable fvars resolved). So `substFvars e_s full_map`
  = `substFvars e_s []` = `e_s`. Need helper: `substFvars_no_matching_fvars`.
- When IH returned `sm = full_map`: trivially compatible.

## Key helper lemma needed

```
substFvars_no_matching_fvars :
  (∀ (x : Tbase.Identifier) v, (x, v) ∈ sm → x ∉ freeVarIdents e) →
  substFvars e sm = e
```
where `freeVarIdents` extracts the identifier names from fvars in `e`.

Alternatively, a stronger property:
```
substFvars_canonical :
  isCanonicalValue F v → substFvars v sm = v
```
Since canonical values are closed (no fvars), substFvars is identity on them.
This covers the `sm = []` cases because the IH's `e_s` is typically canonical
or has only fvars NOT in the environment.

## Steps for each sorry

### Sorry 1: app, factory call (`callOfLFunc (.app m e1 e2) = some (op, args, lfunc)`)

1. `eval` maps `eval n'` over `args`, then either inlines body or calls concreteEval.
2. For inlining: use `Step.expand_fn` to step the whole app to `substFvars body (keys.zip args)`.
   Apply IH to the result. With reformulated theorem, choose `e' = IH's e'`.
   `substFvars e' full_map` = `eval n' σ (substFvars body (keys.zip args))` (from IH).
   Need: `eval n' σ (substFvars body (keys.zip args))` = `eval n' σ (substFvars body (keys.zip (args.map (eval n'))))`.
   This requires that evaluating args before or after substitution is equivalent.
   **Sub-lemma needed:** `substFvars_eval_args_commute` — when factory formals are
   disjoint from env variables (guaranteed by WF), substituting unevaluated args
   then evaluating = substituting evaluated args then evaluating.
   
   Alternatively, for each arg `a_i`, IH gives `a_i →* a_i_s` with
   `substFvars a_i_s full_map = eval n' σ a_i`. Use `reduce_2_eager` to step
   each arg within the app, then `expand_fn` on the stepped version.

3. For concreteEval: similar to op case. Step args to canonical via IH + lifting,
   then `Step.eval_fn`. Apply IH to result.

4. For no-eval case: `eval` returns `mkApp m op_expr args'`. Choose `e'` as the
   app with stepped args. `substFvars` distributes, each component matches by IH.

### Sorry 2: app, non-factory (`callOfLFunc = none`)

`evalCore` dispatches to `evalApp n' σ e e1 e2`:
- `e1' = eval n' σ e1`, `e2' = eval n' σ e2`
- Case split on `e1'`:

**Case e1' = .abs mAbs _ _ body:**
  `eval` does beta: `subst (... e2') body`, then possibly re-evaluates.
  1. IH on e1: `e1 →* e1_s`, `substFvars e1_s full_map = .abs ...` (mod metadata).
     Since `.abs` with `substFvars` applied is the eval result, `e1_s` is the
     original abs (from the abs case of IH, which returns `e' = e, sm = full_map`).
  2. IH on e2: `e2 →* e2_s`, `substFvars e2_s full_map = e2'` (mod metadata).
  3. Lift: `.app m e1 e2 →* .app m e1_s e2_s` via `StepStar_reduce_1` + `StepStar_reduce_2_eager`.
  4. If `e2_s` after `substFvars` is canonical: can use `Step.beta`.
     But `substFvars` happens conceptually, not via Step. The gap: Step.beta
     needs the actual canonical value, but we only have `e2_s` whose `substFvars`
     equals the canonical value.
  5. **Resolution with reformulated theorem:** Choose `e' = .app m e1_s e2_s`.
     Then `substFvars (.app m e1_s e2_s) full_map = .app m (substFvars e1_s full_map) (substFvars e2_s full_map)`
     = `.app m (eval n' σ e1) (eval n' σ e2)` (mod metadata).
     But `eval` further reduces this via beta + re-eval. So we'd need MORE steps.
     
     Alternative: if `e1_s` is already `.abs` (not just after substFvars), use beta
     directly. But the abs IH returns `e' = .abs` with `sm = full_map`, meaning
     `e1_s = .abs` literally. Then `Step.beta` applies if `e2_s` is canonical.
     If `e2_s` is not canonical but `substFvars e2_s full_map` is, we're stuck.
     
     **This is the hardest sub-case.** May need to strengthen IH to also return
     that `e'` is "substFvars-canonical" (canonical after applying full_map).

**Case e1' = .op:**
  `eval` does eta-expansion via `mkAbsOfArity`. Use `reduce_1` to step e1,
  then the eta-expanded form can be handled by factory call logic or further IH.

**Case e1' = other:**
  `eval` returns `.app e.metadata e1' e2'`. Choose `e' = .app m e1_s e2_s`.
  `substFvars` distributes. Each component matches by IH. ✓ (with reformulated theorem)

### Sorry 3: ite (structural proof done, sm gap)

With reformulated theorem (always `full_map`):
1. IH on c, t, f: `c →* c_s`, `t →* t_s`, `f →* f_s`.
2. Lift: `.ite m c t f →* .ite m c_s t_s f_s` (already proved).
3. Choose `e' = .ite m c_s t_s f_s`.
4. `substFvars (.ite m c_s t_s f_s) full_map`
   = `.ite m (substFvars c_s full_map) (substFvars t_s full_map) (substFvars f_s full_map)`
   (by `substFvars_ite`).
5. By IH: each component's `substFvars ... full_map` = `eval n' σ ...` (mod metadata).
6. `eval (n'+1) σ (.ite m c t f)` unfolds to `evalIte n' σ m c t f`:
   - `c' = eval n' σ c`
   - If `c' = .true _`: result = `eval n' σ t`. But we chose `e' = .ite m c_s t_s f_s`,
     not the resolved branch. **Problem:** eval resolves the ite, but our `e'` doesn't.
   
   **Fix for resolved ite:** When `eval n' σ c` is `.true _`:
   - `c_s` steps to something whose `substFvars ... full_map` = `.true _` (mod metadata).
   - Need additional steps: `ite_reduce_cond` to step condition, then if condition
     becomes literally `.const _ (.boolConst true)`, use `ite_reduce_then`.
   - But `c_s` might be `.fvar x` with `substFvars (.fvar x) full_map = .true _`.
     In that case, `Step.expand_fvar` resolves it, then `ite_reduce_then` fires.
   - After resolving: `e' = t_s` (or further stepped). Apply IH on t.
   
   **Fix for unresolved ite:** When `eval n' σ c` is symbolic:
   - `eval` returns `.ite m c' t' f'` where `c' = eval n' σ c`, etc.
   - Choose `e' = .ite m c_s t_s f_s`. `substFvars` distributes. Each matches by IH. ✓

   So the ite case splits into resolved (true/false) and unresolved sub-cases.
   The resolved sub-case needs extra steps beyond the current structural proof.

### Sorry 4: eq (structural proof done, sm gap)

Analogous to ite. With reformulated theorem:
- Unresolved case: `e' = .eq m e1_s e2_s`, `substFvars` distributes, IH matches. ✓
- Resolved case (both canonical after substFvars): need extra steps to resolve
  fvars in `e1_s`/`e2_s`, then `Step.eq_reduce`. Requires `expand_fvar` steps.
- Short-circuit case (`eqModuloTypes`): eval returns `.true m`. Need to show
  StepStar reaches a state where eq_reduce fires with `eql = true`.

## Summary of required changes

1. **Reformulate theorem:** Drop existential `sm`, always use `full_map`.
2. **Prove `substFvars_no_matching_fvars`** or **`substFvars_canonical`**.
3. **Split ite/eq into resolved vs unresolved sub-cases.**
4. **For resolved sub-cases:** Add extra `expand_fvar` steps to resolve fvars
   before applying `ite_reduce_then/else` or `eq_reduce`.
5. **For app beta sub-case:** Either strengthen IH or handle the interaction
   between `substFvars` and `subst` (beta reduction).

## Alternative: weaker but provable statement

If the full theorem is too complex, consider:
```
∃ e', StepStar F rf e e' ∧
  e'.eraseMetadata = (eval n σ e).eraseMetadata
```
(no substFvars at all). This is provable when the environment maps all fvars
to canonical values AND the expression has no lambdas/quants containing fvars
(i.e., Step can fully reduce everything eval does). For expressions with
lambdas containing fvars, this weaker statement would need `AugStep` that
allows substitution inside binders.

Key tactics likely needed:
- `cases` on `eval n' σ c` result for ite resolved/unresolved split
- `substFvars_ite/app/eq` for distributivity
- `eraseMetadata_ite/app/eq` for metadata erasure distributivity
- `StepStar_trans` for composing step sequences
- `congr` for structural equality after eraseMetadata
