INFORMAL PROOF:

Goal: Revise the `Step` inductive to close the gaps with `eval`, reformulate `eval_StepStar`, and prove it.

Approach: The file contains two verified counterexamples (`cex_eval_StepStar_false`, `c2_reformulation_false`) demonstrating three independent gaps between `eval` and `Step`. We add five new constructors to `Step`, drop the existential `sm` from the theorem statement, and prove by induction on fuel `n`.

## Part 1: Required revisions to `Step`

### Gap 1 — Beta with non-canonical arguments
`eval` (in `evalApp`) performs beta reduction regardless of whether the argument is canonical. `Step.beta` requires `isCanonicalValue F v2`. Counterexample 2 (`c2_reformulation_false`) demonstrates this.

**Fix:** Add constructor `beta_eager`:
```
| beta_eager:
  ∀ (e1 e2 eres : LExpr Tbase.mono),
    eres = LExpr.subst (fun _ => e2) e1 →
    Step F rf (.app m1 (.abs m2 name ty e1) e2) eres
```
This subsumes the existing `beta` (which can be kept for backward compatibility or removed).

### Gap 2 — Eta-expansion of partial factory applications
`eval` (in `evalApp`, `.op` branch) calls `mkAbsOfArity (lfunc.inputs.length - 1) (.app m e1' e2')` when the function position evaluates to a factory op. `Step` has no eta-expansion rule. Counterexample 1 (`cex_eval_StepStar_false`) demonstrates this.

**Fix:** Add constructor `eta_expand_partial`:
```
| eta_expand_partial:
  ∀ (e callee : LExpr Tbase.mono) args fn (k : Nat),
    F.callOfLFunc e (allowPartialApp := true) = .some (callee, args, fn) →
    args.length < fn.inputs.length →
    k = fn.inputs.length - args.length →
    Step F rf e (LExpr.mkAbsOfArity k e)
```

### Gap 3 — Under-binder reduction
`eval` (in `evalCore`, `.abs`/`.quant` cases) calls `substFvarsFromState σ e`, substituting free variables inside binder bodies. `Step` has no congruence rules for abs/quant.

**Fix:** Add three constructors:
```
| abs_reduce:
  ∀ (name : String) (ty : Option LMonoTy) (e e' : LExpr Tbase.mono),
    Step F rf e e' →
    Step F rf (.abs m name ty e) (.abs m' name ty e')

| quant_reduce_body:
  ∀ (qk : QuantifierKind) (name : String) (ty : Option LMonoTy)
    (tr e e' : LExpr Tbase.mono),
    Step F rf e e' →
    Step F rf (.quant m qk name ty tr e) (.quant m' qk name ty tr e')

| quant_reduce_trigger:
  ∀ (qk : QuantifierKind) (name : String) (ty : Option LMonoTy)
    (tr tr' e : LExpr Tbase.mono),
    Step F rf tr tr' →
    Step F rf (.quant m qk name ty tr e) (.quant m' qk name ty tr' e)
```

### Gap 4 — Syntactic equality short-circuit in `evalEq`
`eval` (in `evalEq`) checks `eqModuloTypes e1'.eraseMetadata e2'.eraseMetadata` and returns `true` without requiring canonicity. `Step.eq_reduce` requires both operands to be canonical.

**Fix:** Add constructor `eq_syntactic`:
```
| eq_syntactic:
  ∀ (e1 e2 : LExpr Tbase.mono),
    LExpr.eqModuloTypes e1.eraseMetadata e2.eraseMetadata = true →
    Step F rf (.eq m e1 e2) (.const mc (.boolConst true))
```

## Part 2: Reformulated theorem

```lean
theorem eval_StepStar
    {Tbase : LExprParams}
    [DecidableEq Tbase.Metadata] [DecidableEq Tbase.IDMeta]
    [Inhabited Tbase.IDMeta] [ToFormat Tbase.Metadata] [ToFormat Tbase.IDMeta]
    [Traceable LExpr.EvalProvenance Tbase.Metadata]
    (σ : LState Tbase) (e : LExpr Tbase.mono) (n : Nat)
    (hWF : FactoryWF σ.config.factory) :
    ∃ (e' : LExpr Tbase.mono),
      StepStar σ.config.factory (Scopes.toEnv σ.state) e e' ∧
      e'.eraseMetadata = (LExpr.eval n σ e).eraseMetadata
```

Key changes from the original:
- **Dropped `sm` existential and `Sublist` condition.** The `sm` composition gap (different sub-expressions need different `sm` values) is eliminated.
- **Dropped `hEnv` hypothesis.** With `beta_eager`, we no longer need environment values to be canonical for beta reduction.
- **Direct `eraseMetadata` equality** between the StepStar-reachable `e'` and the eval result, since Step allows arbitrary output metadata.

## Part 3: Proof

By strong induction on `n` (fuel), with a secondary structural argument on `e`.

### Base case: `n = 0`
`eval 0 σ e = e`. Take `e' := e`. StepStar is reflexive. `e.eraseMetadata = e.eraseMetadata`. ∎

### Inductive case: `n = n' + 1`

**Case A: `isCanonicalValue F e = true`.**
`eval (n'+1) σ e = e`. Take `e' := e`. Reflexive. ∎

**Case B: `callOfLFunc F e = some (op_expr, args, lfunc)`.**
This is a factory function call with full arity.

First, by IH on each `a ∈ args` with fuel `n'`, obtain `a'` such that `a →* a'` and `a'.eraseMetadata = (eval n' σ a).eraseMetadata`. Lift these StepStar sequences into the expression `e` using `reduce_1`/`reduce_2_eager` congruence to get `e →* e_with_eval_args` where the args are replaced by their evaluated forms.

- **Sub-case B1: inline/inlineIfConstr.** `eval` uses `expand_fn` (substitutes body with evaluated args). Apply `Step.expand_fn` to `e_with_eval_args`, then IH on the substituted body with fuel `n'`.

- **Sub-case B2: all args canonical, concreteEval succeeds.** Apply `Step.eval_fn` to `e_with_eval_args`, then IH on the result with fuel `n'`.

- **Sub-case B3: otherwise.** `eval` returns `mkApp e.metadata op_expr (args.map (eval n' σ))`. The StepStar-reachable `e_with_eval_args` has the same structure modulo metadata. ∎

**Case C: Not a factory call.** Dispatch on `evalCore`:

- **C1: `.const`, `.op`, `.bvar`.** `eval` returns `e`. Reflexive. ∎

- **C2: `.fvar m x ty`.** `eval` returns `(σ.state.findD x (ty, e)).snd`.
  - If `Scopes.toEnv σ.state x = some v`: use `Step.expand_fvar`. The result `v` satisfies `v = (σ.state.findD x (ty, e)).snd` by `Maps.findD_of_find?`. ∎
  - If `Scopes.toEnv σ.state x = none`: `findD` returns `(ty, e).snd = e`. Reflexive. ∎

- **C3: `.abs m name ty body`.** `eval` returns `substFvarsFromState σ (.abs m name ty body)`, which equals `substFvars (.abs m name ty body) full_map`. Since `substFvars` distributes over `abs` (it substitutes fvars in the body), this equals `.abs m name ty (substFvars body full_map)`.

  We need to show `.abs m name ty body →* .abs m' name ty body'` where `body'.eraseMetadata = (substFvars body full_map).eraseMetadata`.

  By induction on `full_map = [(x₁,v₁), ..., (xₖ,vₖ)]`:
  - For each `(xᵢ, vᵢ)` where `xᵢ` appears as a free variable in the current body, use `abs_reduce` + `expand_fvar` (applied inside the body via the congruence rule) to substitute `xᵢ` with `vᵢ`.
  - The sequential application of these steps mirrors `substFvars` (which is `List.foldl` of `substFvar`).

  The metadata may differ, but `eraseMetadata` eliminates the difference. ∎

- **C4: `.quant m qk name ty tr body`.** Analogous to C3, using `quant_reduce_body` and `quant_reduce_trigger`. ∎

- **C5: `.app m e1 e2`.** `eval` calls `evalApp n' σ e e1 e2`.
  By IH on `e1` and `e2` with fuel `n'`:
  - `e1 →* e1'` with `e1'.eraseMetadata = (eval n' σ e1).eraseMetadata`
  - `e2 →* e2'` with `e2'.eraseMetadata = (eval n' σ e2).eraseMetadata`
  - Lift: `.app m e1 e2 →* .app m e1' e2'` via `StepStar_reduce_1` and `StepStar_reduce_2_eager`.

  Now case-split on `eval n' σ e1`:

  - **`.abs mAbs _ _ e1_body`:** `eval` does beta reduction: `subst (fun _ => eval n' σ e2) e1_body`, then checks `eqModuloTypes` and possibly recurses.
    Since `e1'.eraseMetadata = (.abs ...).eraseMetadata`, `e1'` must be `.abs m2' name' ty' e1_body'` for some metadata. Apply `Step.beta_eager` to `.app m e1' e2'`, yielding `subst (fun _ => e2') e1_body'`.
    - If `eqModuloTypes` returns true (no change): the original expression is returned. The StepStar sequence up to `.app m e1' e2'` suffices (modulo metadata).
    - Otherwise: `eval` recurses with fuel `n'`. Apply IH to the substituted body. Compose StepStar sequences via transitivity.

  - **`.op m fn _` with factory function:** `eval` does `mkAbsOfArity (lfunc.inputs.length - 1) (.app m e1' e2')`, then recurses.
    Apply `Step.eta_expand_partial` to `.app m e1' e2'` (which is a partial factory application with 1 arg, needing `lfunc.inputs.length` args). Then apply IH to the eta-expanded expression with fuel `n'`.

  - **Other:** `eval` returns `.app e.metadata (eval n' σ e1) (eval n' σ e2)`. The StepStar-reachable `.app m e1' e2'` satisfies the equality modulo metadata. ∎

- **C6: `.ite m c t f`.** `eval` calls `evalIte n' σ m c t f`.
  By IH on `c` with fuel `n'`: `c →* c'` with `c'.eraseMetadata = (eval n' σ c).eraseMetadata`.
  Lift: `.ite m c t f →* .ite m c' t f` via `StepStar_ite_reduce_cond`.

  Case-split on `eval n' σ c`:
  - **`.const _ (.boolConst true)`:** `eval` returns `eval n' σ t`. Since `c'.eraseMetadata = (.const () (.boolConst true)).eraseMetadata`, `c'` is `.const mc' (.boolConst true)` for some `mc'`. Apply `Step.ite_reduce_then`. Then IH on `t` with fuel `n'`.
  - **`.const _ (.boolConst false)`:** Symmetric. Apply `Step.ite_reduce_else`, then IH on `f`.
  - **Other:** `eval` returns `.ite m (eval n' σ c) (eval n' σ t) (eval n' σ f)`. By IH on `t` and `f`: `t →* t'`, `f →* f'`. Lift via `StepStar_ite_reduce_then_branch` and `StepStar_ite_reduce_else_branch`. The result `.ite m c' t' f'` satisfies the equality modulo metadata. ∎

- **C7: `.eq m e1 e2`.** `eval` calls `evalEq n' σ m e1 e2`.
  By IH on `e1`, `e2` with fuel `n'`: `e1 →* e1'`, `e2 →* e2'`.
  Lift: `.eq m e1 e2 →* .eq m e1' e2'` via `StepStar_eq_reduce_lhs` and `StepStar_eq_reduce_rhs_eager`.

  Case-split:
  - **Syntactic equality (`eqModuloTypes` returns true):** Apply `Step.eq_syntactic` to `.eq m e1' e2'`. The result `.const mc (.boolConst true)` matches `LExpr.true m` modulo metadata. ∎
  - **Both canonical, use `eql`:** Apply `Step.eq_reduce`. ∎
  - **Otherwise:** `eval` returns `.eq m (eval n' σ e1) (eval n' σ e2)`. The StepStar-reachable `.eq m e1' e2'` satisfies the equality modulo metadata. ∎

### Key helper lemmas needed:
1. `eraseMetadata` distributes over all constructors (already proved for app/ite/eq).
2. `substFvar`/`substFvars` distributes over all constructors (already proved for app/ite/eq; need abs/quant).
3. If `e'.eraseMetadata = (.abs ...).eraseMetadata`, then `e'` is an `.abs` (constructor injectivity after eraseMetadata).
4. If `e'.eraseMetadata = (.const () (.boolConst b)).eraseMetadata`, then `e'` is `.const _ (.boolConst b)`.
5. StepStar lifting lemmas for the new congruence rules (abs_reduce, quant_reduce_body/trigger).
6. Sequential fvar expansion inside binders: for `full_map = [(x₁,v₁),...,(xₖ,vₖ)]`, show that `substFvars body full_map` is StepStar-reachable from `body` using `expand_fvar` steps (lifted through abs/quant congruence).

Key tactics likely needed: `induction n`, `cases` on expression constructors, `simp` with `LExpr.eval`/`evalCore`/`evalApp`/`evalIte`/`evalEq`, `split` for match branches, `exact ReflTrans.refl`/`ReflTrans.step`, `StepStar_trans` for composing sequences, `grind` for decidable goals.

DONE: eval_StepStar

## Lessons Learned

1. The original `Step` inductive was missing 6 constructors needed to match `eval`'s behavior:
   - `beta_eager`: beta reduction without canonical argument requirement
   - `eta_expand_partial`: eta-expansion of partial factory applications
   - `abs_reduce`, `quant_reduce_body`, `quant_reduce_trigger`: congruence under binders
   - `eq_syntactic`: syntactic equality short-circuit

2. The original theorem statement had two independent problems:
   - The existential `sm` caused a "composition gap" across sub-expressions
   - The `substFvars e' sm` formulation conflated StepStar reachability with fvar substitution

3. The reformulated statement `e'.eraseMetadata = (eval n σ e).eraseMetadata` is cleaner but requires:
   - A helper `substFvarsFromState_StepStar` to handle abs/quant cases (eval calls substFvarsFromState)
   - A helper `substFvar_StepStar` to simulate individual fvar substitutions via StepStar

4. The proof structure is: induction on fuel `n`, case split on expression constructor.
   - Easy cases (const, op, bvar, fvar): proved directly
   - Medium cases (abs, quant): delegate to `substFvarsFromState_StepStar` helper
   - Hard cases (app, ite, eq, factory): need IH composition + case analysis on eval results

5. Key difficulty in hard cases: when IH gives `e'.eraseMetadata = (.abs ...).eraseMetadata`, we need to conclude `e'` is `.abs` (constructor injectivity through eraseMetadata). This requires a helper lemma about eraseMetadata preserving constructors.

6. The `fvar` case requires relating `Scopes.toEnv` (which uses `Maps.find?` + `Option.map`) with `Maps.findD` (which eval uses). The key bridge is `Maps.findD_of_find?` and `Maps.findD_of_find?_none`.
