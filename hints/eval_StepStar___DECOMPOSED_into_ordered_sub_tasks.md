# eval_StepStar — DECOMPOSED into ordered sub-tasks

## Goal

For any expression `e` and fuel `n`, there exists `e'` such that
`StepStar F rf e e'` and `e'.eraseMetadata = (eval n σ e).eraseMetadata`.
The proof is by induction on `n`; the base case and the canonical-value
early-return are trivial. The `evalCore` leaf cases (`const`, `op`, `bvar`,
`fvar`) are already done. What remains are **7 sorry's** with the dependency
order below.

---

## Sub-task 1: `substFvar_eraseMetadata_congr` (line 5804)

**Statement:** If `a.eraseMetadata = b.eraseMetadata`, then
`(substFvar a x v).eraseMetadata = (substFvar b x v).eraseMetadata`.

**Approach:** Simultaneous structural induction on `a` and `b`. Since
`eraseMetadata` is a recursive map over the LExpr tree, the hypothesis
`a.eraseMetadata = b.eraseMetadata` forces `a` and `b` to have the same
constructor at each node (with possibly different metadata). For each
constructor pair:
- Leaf cases (`const`, `op`, `bvar`): `substFvar` is identity, so the
  conclusion follows directly from `h`.
- `fvar`: Both sides check `name == x`. Since eraseMetadata preserves the
  name/ty fields, the branch taken is the same for `a` and `b`. If the name
  matches, both become `v` (equal). If not, both stay as-is (use `h`).
- Recursive cases (`abs`, `quant`, `app`, `ite`, `eq`): Inject the
  eraseMetadata equality to get equalities on sub-expressions, apply IH on
  each, then `congr 1`.

**Key difficulty:** The induction must handle the fact that `a` and `b` may
have different metadata at each node. Use `cases a <;> cases b <;> simp_all
[eraseMetadata, replaceMetadata, substFvar]` to align constructors, then
`injection h` to extract sub-equalities.

**Key tactics:** `induction a <;> cases b <;> simp_all`, `injection`,
`congr 1`, `exact ih ...`

**Depends on:** Nothing.

---

## Sub-task 2: `substFvars_eraseMetadata_congr` (line 5812)

**Statement:** If `a.eraseMetadata = b.eraseMetadata`, then
`(substFvars a sm).eraseMetadata = (substFvars b sm).eraseMetadata`.

**Approach:** Induction on `sm` (the substitution map list). `substFvars` is
`List.foldl (fun e (var, s) => substFvar e var s) e sm`.
- Base case (`sm = []`): `substFvars` is identity, use `h`.
- Cons case (`(x, v) :: rest`): After one fold step, we have
  `substFvars (substFvar a x v) rest` vs `substFvars (substFvar b x v) rest`.
  Apply sub-task 1 to get `(substFvar a x v).eraseMetadata = (substFvar b x v).eraseMetadata`,
  then apply IH.

**Key tactics:** `induction sm generalizing a b`, `simp [substFvars, List.foldl]`,
`exact ih _ _ (substFvar_eraseMetadata_congr ...)`

**Depends on:** Sub-task 1.

---

## Sub-task 3: `substFvarsFromState_StepStar` (line 5823)

**Statement:** There exists `e'` with `StepStar F rf e e'` and
`e'.eraseMetadata = (substFvarsFromState σ e).eraseMetadata`.

**Approach:** `substFvarsFromState σ e` unfolds to
`substFvars e (σ.state.toSingleMap.map (fun (x, (_, v)) => (x, v)))`.
Induction on the substitution map `sm`. At each step `(x, v)`:
1. Use `substFvar_StepStar` (already proved) to get `e'` with
   `StepStar F rf e e'` and `e'.eraseMetadata = (substFvar e x v).eraseMetadata`.
2. Apply IH on `e'` with the remaining map. The IH needs
   `e'.eraseMetadata = (substFvar e x v).eraseMetadata` to connect, which is
   where sub-task 2 (`substFvars_eraseMetadata_congr`) is needed.
3. Compose the two StepStar sequences via `StepStar_trans`.

The key subtlety: `substFvar_StepStar` gives us an `e'` that may differ from
`substFvar e x v` in metadata but agrees on `eraseMetadata`. When we continue
folding `substFvars` on `e'` vs on `substFvar e x v`, sub-task 2 ensures the
final results still agree on `eraseMetadata`.

Also need: for each `(x, v)` in the state map, `rf x = some v`. This follows
from `hrf : rf = Scopes.toEnv σ.state` and the definition of `toSingleMap`.

**Key tactics:** Induction on the flattened state map, `StepStar_trans`,
`substFvar_StepStar`, `substFvars_eraseMetadata_congr`.

**Depends on:** Sub-tasks 1, 2; `substFvar_StepStar` (proved).

---

## Sub-task 4: Factory function case (line 5846)

**Statement:** When `callOfLFunc e = some (op_expr, args, lfunc)`, produce
`e'` with `StepStar F rf e e'` and
`e'.eraseMetadata = (eval (n'+1) σ e).eraseMetadata`.

**Approach:** The eval code first maps `eval n'` over `args`, then branches:

**Case 4a — Inline (body exists + inline attr):**
- `eval` computes `substFvars body (inputs.keys.zip evaluated_args)` then
  recurses.
- Use `Step.expand_fn` to step `e` to `substFvars body (inputs.keys.zip args)`
  (with *unevaluated* args).
- Then argue that evaluating args first vs substituting unevaluated args gives
  the same result modulo metadata (this is the hard part — may need an
  auxiliary lemma about `substFvars` commuting with `eval` modulo metadata,
  or use the fact that `eval` on each arg followed by substitution ≈
  substitution followed by `eval`).
- Apply IH on the result.

**Case 4b — ConcreteEval (all args canonical or evalIfConstr):**
- Use `Step.eval_fn` to step `e` to `e'` where `denotefn m args = some e'`.
- But eval first evaluates args. Need to reconcile evaluated vs unevaluated
  args. If all args are already canonical, evaluating them is identity.
- Apply IH on `e'`.

**Case 4c — Symbolic (no eval possible):**
- `eval` returns `mkApp e.metadata op_expr evaluated_args`.
- Use congruence (reduce_1, reduce_2_eager) to step each arg, producing
  `mkApp` with stepped args. Use IH on each arg.

**This is the most complex sub-task.** Consider making it an axiom or
splitting into 4a/4b/4c as separate lemmas.

**Depends on:** Sub-task 3 (for inline case), IH.

---

## Sub-task 5: `evalApp` case (line 5895)

**Statement:** When `callOfLFunc (.app m e1 e2) = none`, produce `e'` with
`StepStar F rf (.app m e1 e2) e'` and
`e'.eraseMetadata = (evalApp n' σ (.app m e1 e2) e1 e2).eraseMetadata`.

**Approach:** `evalApp` evaluates `e1` and `e2` via `eval n'`, then matches
on the result `e1'`:

**Case 5a — `e1'` is `.abs mAbs _ _ body`:**
- By IH, get `e1''` with `StepStar F rf e1 e1''` and
  `e1''.eraseMetadata = e1'.eraseMetadata`.
- By IH, get `e2''` with `StepStar F rf e2 e2''` and
  `e2''.eraseMetadata = e2'.eraseMetadata`.
- Use `StepStar_reduce_1` and `StepStar_reduce_2_eager` to step
  `.app m e1 e2` to `.app m e1'' e2''`.
- Then `eval` does beta reduction: `subst (fun _ => e2') body`. Use
  `Step.beta_eager` to step `.app m (.abs ...) e2''` to the substituted body.
- The `eqModuloTypes` guard: if the result equals the original, eval returns
  `e` (no progress); otherwise recurse with IH.
- Metadata mismatch: `eval` uses `mergeMetadataForSubst` which changes
  metadata, but we only need `eraseMetadata` equality.

**Case 5b — `e1'` is `.op m fn _` with factory function:**
- Step e1 to e1'' (by IH), step e2 to e2'' (by IH).
- `eval` does eta-expansion via `mkAbsOfArity`. Use `Step.eta_expand_partial`.
- Then apply IH on the eta-expanded expression.

**Case 5c — Otherwise:**
- `eval` returns `.app e.metadata e1' e2'`.
- Step e1 to e1'' and e2 to e2'' by IH, compose with congruence lemmas.

**Key tactics:** `StepStar_reduce_1`, `StepStar_reduce_2_eager`,
`Step.beta_eager`, `StepStar_trans`, IH.

**Depends on:** IH, sub-tasks 1–2 (for eraseMetadata reasoning).

---

## Sub-task 6: `evalEq` case (line 5896)

**Statement:** When `callOfLFunc (.eq m e1 e2) = none`, produce `e'` with
`StepStar F rf (.eq m e1 e2) e'` and
`e'.eraseMetadata = (evalEq n' σ m e1 e2).eraseMetadata`.

**Approach:** `evalEq` evaluates both sides via `eval n'`, then branches:

1. By IH, get `e1''` stepping from `e1` with
   `e1''.eraseMetadata = (eval n' σ e1).eraseMetadata`, and similarly `e2''`.
2. Use `StepStar_eq_reduce_lhs` and `StepStar_eq_reduce_rhs_eager` to step
   `.eq m e1 e2` to `.eq m e1'' e2''`.
3. **Syntactic equality branch:** If `eqModuloTypes e1'.eraseMetadata e2'.eraseMetadata`,
   eval returns `true`. Use `Step.eq_syntactic` (the eraseMetadata equality
   from IH lets us transfer the `eqModuloTypes` check).
4. **Canonical + eql branch:** Both canonical → use `Step.eq_reduce`.
5. **Symbolic branch:** eval returns `.eq m e1' e2'`. The stepped expression
   `.eq m e1'' e2''` has matching eraseMetadata.

**Key tactics:** `StepStar_eq_reduce_lhs`, `StepStar_eq_reduce_rhs_eager`,
`Step.eq_syntactic`, `Step.eq_reduce`, IH.

**Depends on:** IH.

---

## Sub-task 7: `evalIte` case (line 5897)

**Statement:** When `callOfLFunc (.ite m c t f) = none`, produce `e'` with
`StepStar F rf (.ite m c t f) e'` and
`e'.eraseMetadata = (evalIte n' σ m c t f).eraseMetadata`.

**Approach:** `evalIte` evaluates `c` via `eval n'`, then matches:

1. By IH on `c`, get `c''` with `StepStar F rf c c''` and
   `c''.eraseMetadata = (eval n' σ c).eraseMetadata`.
2. Use `StepStar_ite_reduce_cond` to step `.ite m c t f` to `.ite m c'' t f`.
3. **True branch:** `eval n' σ c` matches `.true _`. Since
   `c''.eraseMetadata = (.true _).eraseMetadata`, `c''` is `.const _ (boolConst true)`
   (modulo metadata). Use `Step.ite_reduce_then` to step to `t`, then IH on `t`.
4. **False branch:** Symmetric. Use `Step.ite_reduce_else`, then IH on `f`.
5. **Symbolic branch:** eval returns `.ite m c' t' f'` where `c' = eval n' σ c`,
   `t' = eval n' σ t`, `f' = eval n' σ f`. By IH on `t` and `f`, get stepped
   versions. Use `StepStar_ite_reduce_then_branch` and
   `StepStar_ite_reduce_else_branch`.

**Subtlety in cases 3/4:** We need to extract that `c''` is literally a
`.const _ (boolConst true/false)` from the eraseMetadata equality. Since
`eraseMetadata` preserves the constructor, if `(eval n' σ c)` matches
`.const _ (boolConst true)`, then `c''.eraseMetadata = (.const () (boolConst true)).eraseMetadata`,
which means `c'' = .const m' (boolConst true)` for some `m'`. This requires a
small injectivity argument on `eraseMetadata` for the `const` constructor.

**Key tactics:** `StepStar_ite_reduce_cond`, `Step.ite_reduce_then`,
`Step.ite_reduce_else`, `StepStar_ite_reduce_then_branch`,
`StepStar_ite_reduce_else_branch`, IH.

**Depends on:** IH.

---

## Recommended proving order

```
1. substFvar_eraseMetadata_congr     (standalone, structural)
2. substFvars_eraseMetadata_congr    (depends on 1)
3. substFvarsFromState_StepStar      (depends on 1, 2)
7. evalIte case                      (depends on IH only, simplest recursive case)
6. evalEq case                       (depends on IH only)
5. evalApp case                      (depends on IH, moderate complexity)
4. Factory function case             (most complex, depends on 3 + IH)
```

Tasks 5–7 are independent of each other and of task 4, so they can be
attempted in any order after tasks 1–3 are done. Task 7 (evalIte) is
recommended first among them because its structure is the most straightforward.

DONE: eval_StepStar (DECOMPOSED)

## Lessons Learned

### substFvarsFromState_StepStar is likely FALSE
The theorem as stated is false when the state has shadowed variables (same
identifier in multiple scopes) where the inner value contains the shadowed
variable as a free variable.

**Counterexample sketch:**
- State: inner scope maps `x → .fvar x`, outer scope maps `x → .const true`
- `Scopes.toEnv σ.state x = some (.fvar x)` (inner scope wins)
- `substFvarsFromState σ (.fvar x)`:
  1. `substFvar (.fvar x) x (.fvar x) = .fvar x` (identity)
  2. `substFvar (.fvar x) x (.const true) = .const true`
  Result: `.const true`
- StepStar from `.fvar x`:
  - `Step.expand_fvar x (.fvar x)` → `.fvar x` (loops forever)
  - Never reaches `.const true`

**Root cause:** `substFvarsFromState` uses `toSingleMap.flatten` which includes
ALL scope entries (including shadowed ones). But `Scopes.toEnv` only returns the
innermost value. When the inner value contains the variable itself, StepStar
loops while `substFvarsFromState` eventually applies the outer value.

**Fix options:**
1. Add hypothesis to `substFvarsFromState_StepStar` (and `eval_StepStar`):
   state has no duplicate keys across scopes
2. Prove abs/quant cases of `eval_StepStar` directly without this helper
3. Change `substFvarsFromState` to use deduplicated map (can't change defs)

### evalIte proof technique
Use `show` to make the goal explicit, then `unfold LExpr.evalIte; simp only []; split`
to split on the match over `eval n' σ c`. The `split` creates three cases
(true/false/default). For true/false, extract the constructor from eraseMetadata
equality using `cases c' <;> simp_all [eraseMetadata, replaceMetadata]`.

### evalEq/evalApp default branches
Straightforward: step both sides using lifting lemmas, then use
`eraseMetadata_eq`/`eraseMetadata_app` + `congr 1 <;> assumption`.

### evalEq canonical branch needs helper lemmas
`isCanonicalValue` and `eql` need to be shown metadata-independent.
For `isCanonicalValue`: `.const` is trivial; `.abs`/`.quant` need `closed`
preserved by eraseMetadata; factory calls need `callOfLFunc` preserved.

### evalApp abs case needs subst/eraseMetadata interaction
The key difficulty is that `evalApp` uses `subst` with metadata merging
(`mergeMetadataForSubst`), while `Step.beta_eager` uses plain `subst`.
Need to show these agree on `eraseMetadata`.


### substK_eraseMetadata_congr proof technique
Structural induction on `body` with `cases body'` in each branch. Use `LExpr.xxx.inj`
to extract component equalities from the eraseMetadata equality. For `abs` and `quant`,
`subst` the scalar equalities (name, ty, qk) before `congr 1` to avoid unsolved goals.
For `bvar`, after extracting `i = i'` and `subst`, `split` on `if i == k` — the `isTrue`
case needs `exact hs m m'`, the `isFalse` case is `rfl`.

### evalEq canonical branch technique
Use `isCanonicalValue_eraseMetadata_congr` to transfer canonicity from eval results to
stepped results. Then `Step.eq_reduce` with the transferred canonicity. Show `eql` results
match via `simp only [LExpr.eql, LExpr.eqModuloTypes, h1_eq, h2_eq]`. Finally
`cases eql ... <;> simp [eraseMetadata, replaceMetadata, LExpr.true, LExpr.false, LExpr.boolConst]`.

### evalApp abs case technique
1. `rw [heq_abs] at h1_eq` to substitute the abs match
2. `cases e1'` to extract abs structure; `simp [eraseMetadata, replaceMetadata] at h1_eq` for body equality
3. `split` on `eqModuloTypes` — true case is trivial (`ReflTrans.refl`)
4. False case: `Step.beta_eager` for beta reduction, `subst_eraseMetadata_congr` + `replaceMetadata1_eraseMetadata` to connect substitution results, `eval_eraseMetadata_congr` to connect eval results

### Dependent elimination pitfall
When extracting component equalities from `eraseMetadata` equalities, `obtain ⟨_, _, h⟩ := h1_eq`
fails with "Dependent elimination failed" because `replaceMetadata` terms can't be unified.
Use `simp [eraseMetadata, replaceMetadata] at h1_eq` (NOT `simp only`) to get injection,
then `h1_eq.2.2` etc. Or use `LExpr.xxx.inj` + `subst` for scalar fields.
