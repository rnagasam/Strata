/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.DL.Lambda.LExpr
import all Strata.DL.Lambda.LExpr
public import Strata.DL.Lambda.LExprEval
import all Strata.DL.Lambda.LExprEval
public import Strata.DL.Lambda.LExprWF
import all Strata.DL.Lambda.LExprWF
public import Strata.DL.Lambda.LState
import all Strata.DL.Lambda.LState
import all Strata.DL.Lambda.Factory
import all Strata.DL.Lambda.Scopes
import all Strata.DL.Util.Map
public import Strata.DL.Util.Relations

---------------------------------------------------------------------

namespace Lambda

public section

variable {Tbase : LExprParams} [DecidableEq Tbase.Metadata]
    [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta]

open Lambda

/--
A free variable -> expression mapping.
-/
abbrev Env (Tbase:LExprParams) := Tbase.Identifier → Option (LExpr Tbase.mono)

def Scopes.toEnv (s:Scopes Tbase) : Env Tbase :=
  fun t => (s.find? t).map (·.snd)

/--
A small-step semantics for `LExpr`.

Currently only defined for expressions paremeterized by `LMonoTy`, but it will
be expanded to an arbitrary type in the future.

The order of constructors matter because the `constructor` tactic will rely on
it.

This small-step definitions faithfully follows the behavior of `LExpr.eval`,
except that:
1. This inductive definition may get stuck early when there is no
   assignment to a free variable available.

2. This semantics does not describe how metadata must change, because
   metadata must not affect evaluation semantics. Different concrete evaluators
   like `LExpr.eval` can have different strategy for updating metadata.
-/
inductive Step (F:@Factory Tbase) (rf:Env Tbase)
  : LExpr Tbase.mono → LExpr Tbase.mono → Prop where
/-- A free variable. Stuck if `fvar` does not exist in `FreeVarMap`. -/
| expand_fvar:
  ∀ (x:Tbase.Identifier) (e:LExpr Tbase.mono),
    rf x = .some e →
    Step F rf (.fvar m x ty) e

/-- Call-by-value semantics: beta reduction. -/
| beta:
  ∀ (e1 v2 eres:LExpr Tbase.mono),
    LExpr.isCanonicalValue F v2 →
    eres = LExpr.subst (fun _ => v2) e1 →
    Step F rf (.app m1 (.abs m2 name ty e1) v2) eres

/-- Call-by-value semantics: argument evaluation. -/
| reduce_2:
  ∀ (v1 e2 e2':LExpr Tbase.mono),
    LExpr.isCanonicalValue F v1 →
    Step F rf e2 e2' →
    Step F rf (.app m v1 e2) (.app m' v1 e2')

/-- Call-by-value semantics: function evaluation. -/
| reduce_1:
  ∀ (e1 e1' e2:LExpr Tbase.mono),
    Step F rf e1 e1' →
    Step F rf (.app m e1 e2) (.app m' e1' e2)

/-- Evaluation of `ite`: condition is true, select "then" branch. -/
| ite_reduce_then:
  ∀ (ethen eelse:LExpr Tbase.mono),
    Step F rf (.ite m (.const mc (.boolConst true)) ethen eelse) ethen

/-- Evaluation of `ite`: condition is false, select "else" branch. -/
| ite_reduce_else:
  ∀ (ethen eelse:LExpr Tbase.mono),
    Step F rf (.ite m (.const mc (.boolConst false)) ethen eelse) eelse

/-- Evaluation of `ite` condition. -/
| ite_reduce_cond:
  ∀ (econd econd' ethen eelse:LExpr Tbase.mono),
    Step F rf econd econd' →
    Step F rf (.ite m econd ethen eelse) (.ite m' econd' ethen eelse)

/-- Evaluation of `ite` "then" branch (when condition is not yet resolved). -/
| ite_reduce_then_branch:
  ∀ (econd ethen ethen' eelse:LExpr Tbase.mono),
    Step F rf ethen ethen' →
    Step F rf (.ite m econd ethen eelse) (.ite m' econd ethen' eelse)

/-- Evaluation of `ite` "else" branch (when condition is not yet resolved). -/
| ite_reduce_else_branch:
  ∀ (econd ethen eelse eelse':LExpr Tbase.mono),
    Step F rf eelse eelse' →
    Step F rf (.ite m econd ethen eelse) (.ite m' econd ethen eelse')

/-- Evaluation of equality. Reduce after both operands evaluate to values. -/
| eq_reduce:
  ∀ (e1 e2 eres:LExpr Tbase.mono)
    (H1:LExpr.isCanonicalValue F e1)
    (H2:LExpr.isCanonicalValue F e2),
    eres = .const mc (.boolConst (LExpr.eql F e1 e2 H1 H2)) →
    Step F rf (.eq m e1 e2) eres

/-- Evaluation of the left-hand side of an equality. -/
| eq_reduce_lhs:
  ∀ (e1 e1' e2:LExpr Tbase.mono),
    Step F rf e1 e1' →
    Step F rf (.eq m e1 e2) (.eq m' e1' e2)

/-- Evaluation of the right-hand side of an equality. -/
| eq_reduce_rhs:
  ∀ (v1 e2 e2':LExpr Tbase.mono),
    LExpr.isCanonicalValue F v1 →
    Step F rf e2 e2' →
    Step F rf (.eq m v1 e2) (.eq m' v1 e2')

/-- Evaluate a built-in function when a body expression is available in the
`Factory` argument `F`. This is consistent with what `LExpr.eval` does (modulo
the `inline` flag). Note that it might also be possible to evaluate with
`eval_fn`. A key correctness property is that doing so will yield the same
result. Note that this rule does not enforce an evaluation order. -/
| expand_fn:
  ∀ (e callee fnbody new_body:LExpr Tbase.mono) args fn,
    F.callOfLFunc e = .some (callee,args,fn) →
    fn.body = .some fnbody →
    new_body = LExpr.substFvars fnbody (fn.inputs.keys.zip args) →
    Step F rf e new_body

/-- Evaluate a built-in function when a concrete evaluation function is
available in the `Factory` argument `F`.  Note that it might also be possible to
evaluate with `expand_fn`. A key correctness property is that doing so will
yield the same result. Note that this rule does not enforce an evaluation
order. -/
| eval_fn:
  ∀ (e callee e':LExpr Tbase.mono) args fn denotefn,
    F.callOfLFunc e = .some (callee,args,fn) →
    fn.concreteEval = .some denotefn →
    .some e' = denotefn m args →
    Step F rf e e'

/-- Evaluate a single argument of a built-in function call in place.
This allows stepping individual arguments before applying `expand_fn` or
`eval_fn`, bridging the gap between `eval` (which pre-evaluates all args)
and the one-shot function rules. -/
| reduce_fn_arg:
  ∀ (e callee : LExpr Tbase.mono) (args : List (LExpr Tbase.mono))
    (fn : @LFunc Tbase) (i : Nat) (arg arg' : LExpr Tbase.mono),
    F.callOfLFunc e = .some (callee, args, fn) →
    args[i]? = .some arg →
    Step F rf arg arg' →
    Step F rf e (LExpr.mkApp e.metadata callee (args.set i arg'))


omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
theorem step_const_stuck:
  ∀ (F:@Factory Tbase) r x e,
  ¬ Step F r (.const m x) e := by
  intros
  intro H
  contradiction

/--
Multi-step execution: reflexive transitive closure of single steps.
-/
def StepStar (F:@Factory Tbase) (rf:Env Tbase)
  : LExpr Tbase.mono → LExpr Tbase.mono → Prop :=
  ReflTrans (Step F rf)

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta] in
private theorem toEnv_findD_snd
    (s : Scopes Tbase) (x : Tbase.Identifier) (d : Option LMonoTy × LExpr Tbase.mono)
    (v : LExpr Tbase.mono)
    [DecidableEq Tbase.Identifier] :
    Scopes.toEnv s x = .some v → (s.findD x d).snd = v := by
  unfold Scopes.toEnv
  intro h
  cases hf : s.find? x with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    have := Maps.findD_eq_of_find_some s x d p hf
    rw [this, h]

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
private theorem StepStar_app_left
    (F : @Factory Tbase) (rf : Env Tbase)
    (e1 e1' e2 : LExpr Tbase.mono) :
    StepStar F rf e1 e1' →
    StepStar F rf (.app m e1 e2) (.app m e1' e2) := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.reduce_1 _ _ _ hxy) ih

private theorem StepStar_app_right
    (F : @Factory Tbase) (rf : Env Tbase)
    (v1 e2 e2' : LExpr Tbase.mono)
    (hv : LExpr.isCanonicalValue F v1) :
    StepStar F rf e2 e2' →
    StepStar F rf (.app m v1 e2) (.app m v1 e2') := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.reduce_2 _ _ _ hv hxy) ih

private theorem StepStar_eq_lhs
    (F : @Factory Tbase) (rf : Env Tbase)
    (e1 e1' e2 : LExpr Tbase.mono) :
    StepStar F rf e1 e1' →
    StepStar F rf (.eq m e1 e2) (.eq m e1' e2) := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.eq_reduce_lhs _ _ _ hxy) ih

private theorem StepStar_eq_rhs
    (F : @Factory Tbase) (rf : Env Tbase)
    (v1 e2 e2' : LExpr Tbase.mono)
    (hv : LExpr.isCanonicalValue F v1) :
    StepStar F rf e2 e2' →
    StepStar F rf (.eq m v1 e2) (.eq m v1 e2') := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.eq_reduce_rhs _ _ _ hv hxy) ih

private theorem StepStar_ite_cond
    (F : @Factory Tbase) (rf : Env Tbase)
    (c c' t f : LExpr Tbase.mono) :
    StepStar F rf c c' →
    StepStar F rf (.ite m c t f) (.ite m c' t f) := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.ite_reduce_cond _ _ _ _ hxy) ih

private theorem StepStar_ite_then
    (F : @Factory Tbase) (rf : Env Tbase)
    (c t t' f : LExpr Tbase.mono) :
    StepStar F rf t t' →
    StepStar F rf (.ite m c t f) (.ite m c t' f) := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.ite_reduce_then_branch _ _ _ _ hxy) ih

private theorem StepStar_ite_else
    (F : @Factory Tbase) (rf : Env Tbase)
    (c t f f' : LExpr Tbase.mono) :
    StepStar F rf f f' →
    StepStar F rf (.ite m c t f) (.ite m c t f') := by
  intro h
  induction h with
  | refl => exact ReflTrans.refl _
  | step x y z hxy _ ih => exact ReflTrans.step _ _ _ (Step.ite_reduce_else_branch _ _ _ _ hxy) ih

/-- If `callOfLFunc e = some (op, args, fn)` and `args'` has the same length,
then `callOfLFunc (mkApp e.metadata op args') = some (op, args', fn)`. -/
private theorem callOfLFunc_mkApp_of_callOfLFunc
    (F : @Factory Tbase) (e op_expr : LExpr Tbase.mono)
    (args args' : List (LExpr Tbase.mono)) (fn : @LFunc Tbase) :
    F.callOfLFunc e = .some (op_expr, args, fn) →
    args'.length = args.length →
    F.callOfLFunc (LExpr.mkApp e.metadata op_expr args') = .some (op_expr, args', fn) := by
  sorry

/-- Lift per-argument evaluation via `StepStar` to the whole factory call
expression, producing `mkApp e.metadata op_expr (args.map (eval n' σ))`. -/
private theorem StepStar_eval_args
    [Traceable LExpr.EvalProvenance Tbase.Metadata]
    (σ : LState Tbase) (e op_expr : LExpr Tbase.mono)
    (args : List (LExpr Tbase.mono)) (fn : @LFunc Tbase) (n' : Nat)
    (h_call : σ.config.factory.callOfLFunc e = .some (op_expr, args, fn))
    (h_fv : ∀ fv, fv ∈ e.freeVars →
      ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
            LExpr.isCanonicalValue σ.config.factory v)
    (ih : ∀ (e e' : LExpr Tbase.mono),
      e' = LExpr.eval (TBase := Tbase) n' σ e →
      (∀ fv, fv ∈ e.freeVars →
        ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
              LExpr.isCanonicalValue σ.config.factory v) →
      StepStar σ.config.factory (Scopes.toEnv σ.state) e e') :
    StepStar σ.config.factory (Scopes.toEnv σ.state) e
      (LExpr.mkApp e.metadata op_expr (args.map (fun a => LExpr.eval n' σ a))) := by
  sorry

/-- Handle the entire callOfLFunc case of eval_StepStar: from the original
expression `e` to the eval result `e'`, when `callOfLFunc e = some (...)`. -/
private theorem eval_StepStar_callOfLFunc_case
    [Traceable LExpr.EvalProvenance Tbase.Metadata]
    (σ : LState Tbase) (e e' : LExpr Tbase.mono) (n' : Nat)
    (op_expr : LExpr Tbase.mono) (args_orig : List (LExpr Tbase.mono))
    (lfunc : @LFunc Tbase)
    (h_call : σ.config.factory.callOfLFunc e = .some (op_expr, args_orig, lfunc))
    (h_canon : ¬ LExpr.isCanonicalValue σ.config.factory e)
    (h_eval : e' = LExpr.eval (TBase := Tbase) (n' + 1) σ e)
    (h_fv : ∀ fv, fv ∈ e.freeVars →
      ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
            LExpr.isCanonicalValue σ.config.factory v)
    (ih : ∀ (e e' : LExpr Tbase.mono),
      e' = LExpr.eval (TBase := Tbase) n' σ e →
      (∀ fv, fv ∈ e.freeVars →
        ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
              LExpr.isCanonicalValue σ.config.factory v) →
      StepStar σ.config.factory (Scopes.toEnv σ.state) e e') :
    StepStar σ.config.factory (Scopes.toEnv σ.state) e e' := by
  -- Transitivity helper
  have trans : ∀ (a b c : LExpr Tbase.mono),
      StepStar σ.config.factory (Scopes.toEnv σ.state) a b →
      StepStar σ.config.factory (Scopes.toEnv σ.state) b c →
      StepStar σ.config.factory (Scopes.toEnv σ.state) a c := by
    intros a b c hab hbc; induction hab with
    | refl => exact hbc
    | step _ _ _ hxy _ iht => exact ReflTrans.step _ _ _ hxy (iht hbc)
  -- Step 1: e →* mkApp e.metadata op_expr args'
  have h_to_mkApp : StepStar σ.config.factory (Scopes.toEnv σ.state) e
      (LExpr.mkApp e.metadata op_expr (args_orig.map (fun a => LExpr.eval n' σ a))) :=
    StepStar_eval_args σ e op_expr args_orig lfunc n' h_call h_fv ih
  -- Unfold eval and resolve the callOfLFunc match
  unfold LExpr.eval at h_eval
  rw [if_neg h_canon, h_call] at h_eval
  -- Now h_eval has the eval body for the callOfLFunc case
  -- Split on inline condition
  rw [h_eval]
  split
  · -- Inline case
    exact trans _ _ _ h_to_mkApp sorry
  · -- Non-inline case
    exact trans _ _ _ h_to_mkApp sorry

theorem eval_StepStar
    [Traceable LExpr.EvalProvenance Tbase.Metadata] :
    ∀ (σ : LState Tbase) (e e' : LExpr Tbase.mono) (n : Nat),
      e' = LExpr.eval (TBase := Tbase) n σ e →
      (∀ fv, fv ∈ e.freeVars →
        ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
              LExpr.isCanonicalValue σ.config.factory v) →
      StepStar σ.config.factory (Scopes.toEnv σ.state) e e' := by
  intros σ e e' n h_eval h_fv
  induction n generalizing e e'
  case zero =>
    simp [LExpr.eval] at h_eval
    rw [h_eval]
    exact ReflTrans.refl e
  case succ n' ih =>
    have h_eval_orig := h_eval
    unfold LExpr.eval at h_eval
    by_cases h_canon : LExpr.isCanonicalValue σ.config.factory e
    · rw [if_pos h_canon] at h_eval
      rw [h_eval]; exact ReflTrans.refl e
    · rw [if_neg h_canon] at h_eval
      cases h_call : σ.config.factory.callOfLFunc e with
      | some call_data =>
        obtain ⟨op_expr, args_orig, lfunc⟩ := call_data
        -- Use the helper lemma which handles all eval branches
        exact eval_StepStar_callOfLFunc_case σ e e' n' op_expr args_orig lfunc
          h_call h_canon h_eval_orig h_fv ih
      | none =>
        rw [h_call] at h_eval
        cases e with
        | const m c =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          rw [h_eval]; exact ReflTrans.refl _
        | op m name ty =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          rw [h_eval]; exact ReflTrans.refl _
        | bvar m k =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          rw [h_eval]; exact ReflTrans.refl _
        | fvar m x ty =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          have h_fv_in : ⟨x, ty⟩ ∈ (LExpr.fvar m x ty).freeVars := by
            simp [LExpr.freeVars]
          obtain ⟨v, h_env, _⟩ := h_fv ⟨x, ty⟩ h_fv_in
          -- h_env : σ.state.toEnv (x, ty).fst = some v
          -- h_eval : e' = (σ.state.findD x (ty, .fvar m x ty)).snd
          -- Need to show StepStar from .fvar to e'
          -- First show e' = v using toEnv/findD consistency
          have h_e'v : e' = v := by
            rw [h_eval]
            unfold Scopes.toEnv at h_env
            -- Unify DecidableEq instances
            have inst_eq : ‹DecidableEq Tbase.Identifier› =
                (fun a b => instDecidableEqIdentifier a b) := by
              funext a b; exact Subsingleton.elim _ _
            cases hf : @Maps.find? _ _ ‹DecidableEq Tbase.Identifier› σ.state x with
            | none => simp [hf] at h_env
            | some p =>
              simp [hf] at h_env
              rw [inst_eq] at hf
              rw [@Maps.findD_eq_of_find_some _ _ (fun a b => instDecidableEqIdentifier a b) σ.state x _ p hf]
              exact h_env
          rw [h_e'v]
          exact ReflTrans.step _ v _ (Step.expand_fvar x _ h_env) (ReflTrans.refl v)
        | abs _ _ _ _ => sorry
        | quant _ _ _ _ _ _ => sorry
        | app m e1 e2 =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          have h_fv1 : ∀ fv, fv ∈ e1.freeVars → ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧ LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; left; exact hfv
          have h_fv2 : ∀ fv, fv ∈ e2.freeVars → ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧ LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; right; exact hfv
          have h_step1 : StepStar σ.config.factory (Scopes.toEnv σ.state) e1 (LExpr.eval n' σ e1) := ih e1 _ rfl h_fv1
          have h_step2 : StepStar σ.config.factory (Scopes.toEnv σ.state) e2 (LExpr.eval n' σ e2) := ih e2 _ rfl h_fv2
          have h_left : StepStar σ.config.factory (Scopes.toEnv σ.state) (.app m e1 e2) (.app m (LExpr.eval n' σ e1) e2) :=
            StepStar_app_left σ.config.factory (Scopes.toEnv σ.state) e1 (LExpr.eval n' σ e1) e2 h_step1
          -- Unfold evalApp and inline let bindings so split can see the match
          unfold LExpr.evalApp at h_eval
          simp only [] at h_eval
          -- Split on the match over (eval n' σ e1)
          split at h_eval
          · -- abs branch
            rename_i mAbs _ _ body heq_e1
            split at h_eval
            · -- eqModuloTypes = true (fixed point)
              rw [h_eval]; exact ReflTrans.refl _
            · -- eqModuloTypes = false: BLOCKED (metadata mismatch)
              sorry
          · -- op branch
            sorry
          · -- default branch: e' = .app (.app m e1 e2).metadata (eval n' σ e1) (eval n' σ e2)
            sorry
        | eq m_eq e1 e2 =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          unfold LExpr.evalEq at h_eval
          dsimp only at h_eval
          -- Split free variable hypotheses
          have h_fv1 : ∀ fv, fv ∈ e1.freeVars →
              ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                    LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; left; exact hfv
          have h_fv2 : ∀ fv, fv ∈ e2.freeVars →
              ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                    LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; right; exact hfv
          -- Transitivity helper
          have trans : ∀ (a b c : LExpr Tbase.mono),
              StepStar σ.config.factory (Scopes.toEnv σ.state) a b →
              StepStar σ.config.factory (Scopes.toEnv σ.state) b c →
              StepStar σ.config.factory (Scopes.toEnv σ.state) a c := by
            intros a b c hab hbc; induction hab with
            | refl => exact hbc
            | step _ _ _ hxy _ iht => exact ReflTrans.step _ _ _ hxy (iht hbc)
          -- StepStar for lhs lifted to eq context
          have h_eq_lhs : StepStar σ.config.factory (Scopes.toEnv σ.state)
              (.eq m_eq e1 e2) (.eq m_eq (LExpr.eval n' σ e1) e2) :=
            StepStar_eq_lhs σ.config.factory (Scopes.toEnv σ.state)
              e1 (LExpr.eval n' σ e1) e2 (ih e1 _ rfl h_fv1)
          -- Case split on evalEq branches
          by_cases h_eqmod : LExpr.eqModuloTypes (LExpr.eval n' σ e1).eraseMetadata (LExpr.eval n' σ e2).eraseMetadata = true
          · -- Case A: eqModuloTypes short-circuit — no Step rule
            simp [h_eqmod] at h_eval
            sorry
          · -- eqModuloTypes false
            simp [show ¬(LExpr.eqModuloTypes (LExpr.eval n' σ e1).eraseMetadata (LExpr.eval n' σ e2).eraseMetadata) from by simp_all] at h_eval
            by_cases h_canon : LExpr.isCanonicalValue σ.config.factory (LExpr.eval n' σ e1) = true ∧
                                LExpr.isCanonicalValue σ.config.factory (LExpr.eval n' σ e2) = true
            · -- Case B: both canonical
              rw [dif_pos h_canon] at h_eval
              have h_eq_rhs : StepStar σ.config.factory (Scopes.toEnv σ.state)
                  (.eq m_eq (LExpr.eval n' σ e1) e2)
                  (.eq m_eq (LExpr.eval n' σ e1) (LExpr.eval n' σ e2)) :=
                StepStar_eq_rhs σ.config.factory (Scopes.toEnv σ.state)
                  (LExpr.eval n' σ e1) e2 (LExpr.eval n' σ e2)
                  h_canon.left (ih e2 _ rfl h_fv2)
              -- Rewrite the if-expression in h_eval to match Step.eq_reduce output
              have h_if_to_const : ∀ (b : Bool) (md : Tbase.mono.base.Metadata),
                  (if b = true then LExpr.true md else LExpr.false md) =
                  LExpr.const md (LConst.boolConst b) := by
                intros b md; cases b <;> simp [LExpr.true, LExpr.false, LExpr.boolConst]
              rw [h_if_to_const] at h_eval
              rw [h_eval]
              exact trans _ _ _ h_eq_lhs
                (trans _ _ _ h_eq_rhs
                  (ReflTrans.step _ _ _
                    (Step.eq_reduce _ _ _ h_canon.left h_canon.right rfl)
                    (ReflTrans.refl _)))
            · -- Case C: fallthrough
              rw [dif_neg h_canon] at h_eval
              rw [h_eval]
              by_cases h_e1_canon : LExpr.isCanonicalValue σ.config.factory (LExpr.eval n' σ e1) = true
              · exact trans _ _ _ h_eq_lhs
                  (StepStar_eq_rhs σ.config.factory (Scopes.toEnv σ.state)
                    (LExpr.eval n' σ e1) e2 (LExpr.eval n' σ e2)
                    h_e1_canon (ih e2 _ rfl h_fv2))
              · -- e1' not canonical — no congruence rule
                sorry
        | ite m_ite c t el =>
          simp at h_eval
          unfold LExpr.evalCore at h_eval
          unfold LExpr.evalIte at h_eval
          dsimp only at h_eval
          -- Split free variable hypotheses
          have h_fv_c : ∀ fv, fv ∈ c.freeVars →
              ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                    LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; left; exact hfv
          have h_fv_t : ∀ fv, fv ∈ t.freeVars →
              ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                    LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; right; left; exact hfv
          have h_fv_el : ∀ fv, fv ∈ el.freeVars →
              ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                    LExpr.isCanonicalValue σ.config.factory v := by
            intros fv hfv; apply h_fv; simp [LExpr.freeVars]; right; right; exact hfv
          -- Transitivity helper
          have trans : ∀ (a b c : LExpr Tbase.mono),
              StepStar σ.config.factory (Scopes.toEnv σ.state) a b →
              StepStar σ.config.factory (Scopes.toEnv σ.state) b c →
              StepStar σ.config.factory (Scopes.toEnv σ.state) a c := by
            intros a b c hab hbc; induction hab with
            | refl => exact hbc
            | step _ _ _ hxy _ ih => exact ReflTrans.step _ _ _ hxy (ih hbc)
          -- StepStar for condition, lifted to ite context
          have h_ite_c : StepStar σ.config.factory (Scopes.toEnv σ.state)
              (.ite m_ite c t el) (.ite m_ite (LExpr.eval n' σ c) t el) :=
            StepStar_ite_cond σ.config.factory (Scopes.toEnv σ.state)
              c (LExpr.eval n' σ c) t el (ih c _ rfl h_fv_c)
          -- Case split on evaluated condition
          split at h_eval
          · -- c' = .true mc  ⟹  e' = eval n' σ t
            rename_i mc heq
            exact trans _ _ _ h_ite_c (by
              rw [heq]
              exact ReflTrans.step _ t _ (Step.ite_reduce_then t el) (ih t e' h_eval h_fv_t))
          · -- c' = .false mc  ⟹  e' = eval n' σ el
            rename_i mc heq
            exact trans _ _ _ h_ite_c (by
              rw [heq]
              exact ReflTrans.step _ el _ (Step.ite_reduce_else t el) (ih el e' h_eval h_fv_el))
          · -- wildcard  ⟹  e' = .ite m_ite c' t' el'
            rw [h_eval]
            exact trans _ _ _ h_ite_c
              (trans _ _ _ (StepStar_ite_then σ.config.factory (Scopes.toEnv σ.state)
                (LExpr.eval n' σ c) t (LExpr.eval n' σ t) el (ih t _ rfl h_fv_t))
              (StepStar_ite_else σ.config.factory (Scopes.toEnv σ.state)
                (LExpr.eval n' σ c) (LExpr.eval n' σ t) el (LExpr.eval n' σ el)
                (ih el _ rfl h_fv_el)))

end -- public section

section -- counterexample helpers
variable {Tbase : LExprParams} [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta]

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
private theorem step_bvar_stuck :
    ∀ (F : @Factory Tbase) (rf : Env Tbase) (m : Tbase.Metadata) (k : Nat) (e' : LExpr Tbase.mono),
    ¬ Step F rf (.bvar m k) e' := by
  intros F rf m k e' h
  cases h <;> simp_all [Factory.callOfLFunc, getLFuncCall, getLFuncCall.go]

private theorem step_app_bvar_stuck :
    ∀ (F : @Factory Tbase) (rf : Env Tbase) (m : Tbase.Metadata) (k : Nat)
      (e2 e' : LExpr Tbase.mono),
    ¬ Step F rf (.app m (.bvar m k) e2) e' := by
  intros F rf m k e2 e' h
  cases h with
  | reduce_1 _ _ _ h1 => exact step_bvar_stuck F rf m k _ h1
  | reduce_2 _ _ _ hcanon _ =>
    simp [LExpr.isCanonicalValue, Factory.callOfLFunc, getLFuncCall, getLFuncCall.go] at hcanon
  | _ => simp_all [Factory.callOfLFunc, getLFuncCall, getLFuncCall.go]

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
private theorem step_abs_stuck :
    ∀ (F : @Factory Tbase) (rf : Env Tbase) (m : Tbase.Metadata) (name : String)
      (ty : Option LMonoTy) (body : LExpr Tbase.mono) (e' : LExpr Tbase.mono),
    ¬ Step F rf (.abs m name ty body) e' := by
  intros F rf m name ty body e' h
  cases h <;> simp_all [Factory.callOfLFunc, getLFuncCall, getLFuncCall.go]

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
private theorem step_quant_stuck :
    ∀ (F : @Factory Tbase) (rf : Env Tbase) (m : Tbase.Metadata) (k : QuantifierKind)
      (name : String) (ty : Option LMonoTy) (tr body : LExpr Tbase.mono)
      (e' : LExpr Tbase.mono),
    ¬ Step F rf (.quant m k name ty tr body) e' := by
  intros F rf m k name ty tr body e' h
  cases h <;> simp_all [Factory.callOfLFunc, getLFuncCall, getLFuncCall.go]

omit [DecidableEq Tbase.Metadata] [DecidableEq Tbase.Identifier] in
private theorem stepstar_stuck_eq
    (F : @Factory Tbase) (rf : Env Tbase)
    (e e' : LExpr Tbase.mono)
    (h_stuck : ∀ e'', ¬ Step F rf e e'')
    (h_star : StepStar F rf e e') : e = e' := by
  induction h_star with
  | refl => rfl
  | step _ y _ hxy _ => exact absurd hxy (h_stuck y)

end -- counterexample helpers

/-- Counterexample: `eval_StepStar` is false for the app case.
    `.app () (.bvar () 0) (.fvar () x none)` is stuck under `Step` (no rule
    fires because `reduce_2` requires a canonical left side and `reduce_1`
    requires a steppable left side, but `.bvar` is neither), yet `eval`
    evaluates the fvar on the right to its binding, producing a different
    expression. -/
theorem eval_StepStar_app_counterexample :
    ¬ (∀ (Tbase : LExprParams) [DecidableEq Tbase.Metadata]
        [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta]
        [Traceable LExpr.EvalProvenance Tbase.Metadata]
        (σ : LState Tbase) (e e' : LExpr Tbase.mono) (n : Nat),
        e' = LExpr.eval n σ e →
        (∀ fv, fv ∈ e.freeVars →
          ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                LExpr.isCanonicalValue σ.config.factory v) →
        StepStar σ.config.factory (Scopes.toEnv σ.state) e e') := by
  intro h_univ
  let T : LExprParams := ⟨Unit, Unit⟩
  let v : LExpr T.mono := .const () (.intConst 42)
  let F : @Factory T := #[]
  let scope : Scope T := [(⟨"x", ()⟩, (none, v))]
  let σ : LState T := { config := { factory := F }, state := [scope] }
  let e : LExpr T.mono := .app () (.bvar () 0) (.fvar () ⟨"x", ()⟩ none)
  have h_lookup : (Scopes.toEnv σ.state) ⟨"x", ()⟩ = .some v := by
    simp [Scopes.toEnv, σ, scope, Maps.find?, Map.find?]
  have h_fv : ∀ fv, fv ∈ e.freeVars →
      ∃ val, (Scopes.toEnv σ.state) fv.1 = .some val ∧
            LExpr.isCanonicalValue σ.config.factory val := by
    intro fv hfv
    simp [e, LExpr.freeVars] at hfv
    subst hfv
    exact ⟨v, h_lookup, by simp [LExpr.isCanonicalValue, v]⟩
  have h_star := h_univ T σ e (LExpr.eval 2 σ e) 2 rfl h_fv
  have h_eq := stepstar_stuck_eq F (Scopes.toEnv σ.state) e (LExpr.eval 2 σ e)
    (fun e'' h => step_app_bvar_stuck F (Scopes.toEnv σ.state) () 0 _ e'' h) h_star
  have h_eval : LExpr.eval 2 σ e ≠ e := by
    simp [e, LExpr.eval, LExpr.evalCore, LExpr.evalApp, LExpr.isCanonicalValue,
          Factory.callOfLFunc, getLFuncCall, getLFuncCall.go,
          Maps.findD, Map.find?, σ, scope, v, F]
  exact h_eval h_eq.symm

/-- Counterexample: `eval_StepStar` is false for the abs case.
    `.abs () "f" none (.fvar () x none)` is stuck under `Step` (no constructor
    reduces inside a lambda body), yet `eval` substitutes the free variable
    via `substFvarsFromState`, producing a different expression. -/
theorem eval_StepStar_abs_counterexample :
    ¬ (∀ (Tbase : LExprParams) [DecidableEq Tbase.Metadata]
        [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta]
        [Traceable LExpr.EvalProvenance Tbase.Metadata]
        (σ : LState Tbase) (e e' : LExpr Tbase.mono) (n : Nat),
        e' = LExpr.eval n σ e →
        (∀ fv, fv ∈ e.freeVars →
          ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                LExpr.isCanonicalValue σ.config.factory v) →
        StepStar σ.config.factory (Scopes.toEnv σ.state) e e') := by
  intro h_univ
  let T : LExprParams := ⟨Unit, Unit⟩
  let v : LExpr T.mono := .const () (.intConst 42)
  let F : @Factory T := #[]
  let scope : Scope T := [(⟨"x", ()⟩, (none, v))]
  let σ : LState T := { config := { factory := F }, state := [scope] }
  let e : LExpr T.mono := .abs () "f" none (.fvar () ⟨"x", ()⟩ none)
  have h_lookup : (Scopes.toEnv σ.state) ⟨"x", ()⟩ = .some v := by
    simp [Scopes.toEnv, σ, scope, Maps.find?, Map.find?]
  have h_fv : ∀ fv, fv ∈ e.freeVars →
      ∃ val, (Scopes.toEnv σ.state) fv.1 = .some val ∧
            LExpr.isCanonicalValue σ.config.factory val := by
    intro fv hfv
    simp [e, LExpr.freeVars] at hfv
    subst hfv
    exact ⟨v, h_lookup, by simp [LExpr.isCanonicalValue, v]⟩
  have h_star := h_univ T σ e (LExpr.eval 1 σ e) 1 rfl h_fv
  have h_eq := stepstar_stuck_eq F (Scopes.toEnv σ.state) e (LExpr.eval 1 σ e)
    (fun e'' h => step_abs_stuck F (Scopes.toEnv σ.state) () "f" none _ e'' h) h_star
  have h_eval : LExpr.eval 1 σ e ≠ e := by
    simp [e, σ, scope, v, F, LExpr.eval, LExpr.isCanonicalValue, LExpr.closed,
          LExpr.freeVars, Factory.callOfLFunc, getLFuncCall, getLFuncCall.go,
          LExpr.evalCore, LExpr.substFvarsFromState, Maps.toSingleMap,
          LExpr.substFvars, LExpr.substFvar]
  exact h_eval h_eq.symm

/-- Counterexample: `eval_StepStar` is false for the quant case.
    `.quant () .all "y" none (.const () (.intConst 0)) (.fvar () x none)` is
    stuck under `Step` (no constructor reduces inside a quantifier body or
    trigger), yet `eval` substitutes the free variable via
    `substFvarsFromState`, producing a different expression. -/
theorem eval_StepStar_quant_counterexample :
    ¬ (∀ (Tbase : LExprParams) [DecidableEq Tbase.Metadata]
        [DecidableEq Tbase.Identifier] [DecidableEq Tbase.IDMeta]
        [Traceable LExpr.EvalProvenance Tbase.Metadata]
        (σ : LState Tbase) (e e' : LExpr Tbase.mono) (n : Nat),
        e' = LExpr.eval n σ e →
        (∀ fv, fv ∈ e.freeVars →
          ∃ v, (Scopes.toEnv σ.state) fv.1 = .some v ∧
                LExpr.isCanonicalValue σ.config.factory v) →
        StepStar σ.config.factory (Scopes.toEnv σ.state) e e') := by
  intro h_univ
  let T : LExprParams := ⟨Unit, Unit⟩
  let v : LExpr T.mono := .const () (.intConst 42)
  let F : @Factory T := #[]
  let scope : Scope T := [(⟨"x", ()⟩, (none, v))]
  let σ : LState T := { config := { factory := F }, state := [scope] }
  let e : LExpr T.mono := .quant () .all "y" none (.const () (.intConst 0)) (.fvar () ⟨"x", ()⟩ none)
  have h_lookup : (Scopes.toEnv σ.state) ⟨"x", ()⟩ = .some v := by
    simp [Scopes.toEnv, σ, scope, Maps.find?, Map.find?]
  have h_fv : ∀ fv, fv ∈ e.freeVars →
      ∃ val, (Scopes.toEnv σ.state) fv.1 = .some val ∧
            LExpr.isCanonicalValue σ.config.factory val := by
    intro fv hfv
    simp [e, LExpr.freeVars] at hfv
    subst hfv
    exact ⟨v, h_lookup, by simp [LExpr.isCanonicalValue, v]⟩
  have h_star := h_univ T σ e (LExpr.eval 1 σ e) 1 rfl h_fv
  have h_eq := stepstar_stuck_eq F (Scopes.toEnv σ.state) e (LExpr.eval 1 σ e)
    (fun e'' h => step_quant_stuck F (Scopes.toEnv σ.state) () .all "y" none _ _ e'' h) h_star
  have h_eval : LExpr.eval 1 σ e ≠ e := by
    simp [e, σ, scope, v, F, LExpr.eval, LExpr.isCanonicalValue, LExpr.closed,
          LExpr.freeVars, Factory.callOfLFunc, getLFuncCall, getLFuncCall.go,
          LExpr.evalCore, LExpr.substFvarsFromState, Maps.toSingleMap,
          LExpr.substFvars, LExpr.substFvar]
  exact h_eval h_eq.symm

end Lambda
