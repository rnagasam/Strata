/-
  Copyright Strata Contributors
  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import Strata.Experiment.HM.AlgorithmW
import Strata.Experiment.HM.Erasure
import Strata.Experiment.HM.WellTyped

/-! ## Alternative Soundness via W_well_typed + HasTypeA_implies_HasType

Proves `W_ctxCompat`: if `W Γ e n = .ok (S, ae, n')` then
`ae.ctxCompat (S.applyCtx Γ)`.
-/

namespace HM

---------------------------------------------------------------------
-- Helper: substVar α τ is the same as applying the singleton subst [(α, τ)]
---------------------------------------------------------------------

private theorem substVar_eq_apply_singleton (α : Nat) (τ : Ty) (t : Ty) :
    t.substVar α τ = Subst.apply [(α, τ)] t := by
  induction t using Ty.ind' with
  | hvar n =>
    simp [Ty.substVar, Subst.apply, Map.find?]
    split
    · simp_all
    · grind
  | hcon name args ih =>
    simp only [Ty.substVar, Subst.apply, List.attach_map_val]
    congr 1
    induction args <;> simp_all

---------------------------------------------------------------------
-- Helper: Scheme.open α τ on a scheme with α at the head of vars
---------------------------------------------------------------------

private theorem Scheme.open_head (α : Nat) (τ : Ty) (rest : List Nat) (body : Ty) :
    Scheme.open α τ ⟨α :: rest, body⟩ = ⟨(α :: rest).removeAll [α], body.substVar α τ⟩ := by
  simp [Scheme.open]

---------------------------------------------------------------------
-- Helper: openAll on a scheme whose vars are already empty is id
---------------------------------------------------------------------

private theorem Scheme.openAll_mono (subst : List (Nat × Ty)) (τ : Ty) :
    Scheme.openAll subst (Scheme.mono τ) = Scheme.mono τ := by
  simp [Scheme.mono]
  induction subst with
  | nil => simp [Scheme.openAll, List.foldl]
  | cons p rest ih =>
    simp [Scheme.openAll, List.foldl] at *
    rw [show (List.foldl (fun acc x => Scheme.open x.1 x.2 acc) (Scheme.open p.1 p.2 ⟨[], τ⟩) rest)
        = Scheme.openAll rest (Scheme.open p.1 p.2 ⟨[], τ⟩) from rfl]
    simp [Scheme.open]
    exact ih

---------------------------------------------------------------------
-- Helper: apply with cons decomposes into substVar + apply of rest
---------------------------------------------------------------------

private theorem Subst.apply_cons_eq (v : Nat) (τ : Ty) (rest : Subst) (body : Ty)
    (hid : rest.apply τ = τ) :
    Subst.apply ((v, τ) :: rest) body = rest.apply (body.substVar v τ) := by
  have h1 : ((v, τ) :: rest : Subst) = rest.compose (show Subst from [(v, τ)]) := by
    show (v, τ) :: rest = Map.fmap (rest.apply ·) (show Subst from [(v, τ)]) ++ rest
    show (v, τ) :: rest = (v, rest.apply τ) :: rest; rw [hid]
  rw [h1, Subst.apply_compose]
  congr 1
  induction body using Ty.ind' with
  | hvar n => simp [Ty.substVar, Subst.apply, Map.find?]; split <;> grind
  | hcon name args ih =>
    simp only [Ty.substVar, Subst.apply, List.attach_map_val]; congr 1; induction args <;> simp_all

private theorem Map.find?_none_of_keys_lt {S : List (Nat × Ty)} {m : Nat}
    (h : ∀ p ∈ S, p.1 < m) : Map.find? S m = none := by
  induction S with
  | nil => simp [Map.find?]
  | cons hd tl ih =>
    simp only [Map.find?]; have : ¬(hd.1 = m) := by have := h hd (by simp); omega
    simp [this]; exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem mapIdx_keys_lt (vars : List Nat) (n m : Nat)
    (h : ∀ α ∈ vars, α < m) :
    ∀ p ∈ vars.mapIdx (fun i (α : Nat) => (α, Ty.var (n + i))), p.1 < m := by
  intro ⟨k, v⟩ hmem; rw [List.mem_mapIdx] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  have : k = vars[i] := by have := Prod.ext_iff.mp heq; simp at this; exact this.1.symm
  rw [this]; exact h _ (List.getElem_mem hi)

---------------------------------------------------------------------
-- Helper: instantiate produces an instance of the scheme
-- Requires: bound vars are fresh (< n) and distinct (Nodup)
---------------------------------------------------------------------

theorem Scheme.instantiate_isInstanceOf (σ : Scheme) (n : Nat)
    (hfresh : ∀ α ∈ σ.vars, α < n) (hnodup : σ.vars.Nodup) :
    σ.isInstanceOf (σ.instantiate n).1 := by
  obtain ⟨vars, body⟩ := σ
  simp only [isInstanceOf, instantiate]
  refine ⟨vars.mapIdx (fun i α => (α, Ty.var (n + i))), ?_⟩
  induction vars generalizing body n with
  | nil =>
    simp [Scheme.openAll, Scheme.mono, List.mapIdx_nil]; exact (Subst.id_apply body).symm
  | cons v vs ih =>
    rw [List.mapIdx_cons]
    show Scheme.openAll (List.mapIdx (fun i α => (α, Ty.var (n + (i + 1)))) vs)
      (Scheme.open v (Ty.var (n + 0)) ⟨v :: vs, body⟩) = _
    simp only [Scheme.open, List.mem_cons_self, ↓reduceIte, Nat.add_zero]
    have hv_notin : v ∉ vs := (List.nodup_cons.mp hnodup).1
    rw [show (v :: vs).removeAll [v] = vs from by
      simp [List.removeAll]; intro x hx heq; exact absurd (heq ▸ hx) hv_notin]
    have hfun_eq : (fun i (α : Nat) => (α, Ty.var (n + (i + 1)))) = (fun i (α : Nat) => (α, Ty.var ((n + 1) + i))) := by
      funext i α; simp; omega
    rw [hfun_eq, ih (n + 1) (body.substVar v (Ty.var n))
      (fun α hα => Nat.lt_succ_of_lt (hfresh α (by simp [hα])))
      ((List.nodup_cons.mp hnodup).2)]
    congr 1
    have hkeys : ∀ p ∈ vs.mapIdx (fun i (α : Nat) => (α, Ty.var ((n + 1) + i))), p.1 < n :=
      mapIdx_keys_lt vs (n + 1) n (fun α hα => hfresh α (by simp [hα]))
    exact (Subst.apply_cons_eq v (Ty.var n) _ body (by simp [Subst.apply, Map.find?_none_of_keys_lt hkeys])).symm

---------------------------------------------------------------------
-- Helper: isInstanceOf preserved by applyScheme
-- NOTE: This is FALSE in general due to variable capture in applyScheme.
-- Counterexample: σ=⟨[0], con "f" [var 0, var 1]⟩, t=con "f" [int, var 1], S=[(1, var 0)]
-- We add a no-capture condition: bound vars of σ don't appear in S's range.
---------------------------------------------------------------------

@[simp] theorem Subst.applyScheme_vars (S : Subst) (σ : Scheme) :
    (S.applyScheme σ).vars = σ.vars := by simp [Subst.applyScheme]

theorem W_n_le {n : Nat} {Γ : Ctx} {e : Expr} {S : Subst} {ae : AExpr} {n' : Nat}
    (h : W Γ e n = .ok (S, ae, n')) : n ≤ n' := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x =>
    simp only [bind, Except.bind] at h; split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Scheme.instantiate]
  | case2 Γ n f =>
    simp only [bind, Except.bind] at h; split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Scheme.instantiate]
  | case3 => simp only [Except.ok.injEq] at h; obtain ⟨_, _, rfl⟩ := h; omega
  | case4 Γ n body α =>
    rename_i x ih; simp only [bind, Except.bind] at h; split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have := ih hv₁; omega
  | case5 Γ n e₁ e₂ ih₁ ih₂ =>
    simp only [bind, Except.bind] at h
    repeat (first | split at h | contradiction)
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; dsimp only at hv₂
    have h₁ := ih₁ hv₁; have h₂ := ih₂ S₁ n₁ hv₂; omega
  | case6 Γ n c t f ihc iht ihf =>
    simp only [bind, Except.bind] at h
    repeat (first | split at h | contradiction)
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; dsimp only at hvt hvf
    have := ihc hvc; have := iht S₁ n₁ S₂ hvt; have := ihf S₁ S₂ S₃ n₂ hvf; omega
  | case7 Γ n e₁ e₂ ih₁ ih₂ =>
    simp only [bind, Except.bind] at h
    repeat (first | split at h | contradiction)
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; dsimp only at hv₂
    have := ih₁ hv₁; have := ih₂ S₁ n₁ hv₂; omega
  | case8 Γ n k body =>
    rename_i x ih; simp only [bind, Except.bind] at h
    repeat (first | split at h | contradiction)
    rename_i _ v₁ hv₁ _ S₂ hS₂; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have := ih hv₁; omega
  | case9 => contradiction

---------------------------------------------------------------------
-- Freshness/Nodup propagation through applyCtx
---------------------------------------------------------------------

private theorem applyCtx_fresh_vars (S : Subst) (Γ : Ctx) (n m : Nat) (h : n ≤ m)
    (hfresh : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n) :
    ∀ x σ, (S.applyCtx Γ).vars.find? x = some σ → ∀ α ∈ σ.vars, α < m := by
  intro x σ hfind α hmem; rw [Subst.applyCtx_vars_find?] at hfind
  cases hq : Γ.vars.find? x with
  | none => simp [hq] at hfind
  | some σ₀ => simp [hq] at hfind; subst hfind; simp at hmem; exact Nat.lt_of_lt_of_le (hfresh x σ₀ hq α hmem) h

private theorem applyCtx_fresh_ops (S : Subst) (Γ : Ctx) (n m : Nat) (h : n ≤ m)
    (hfresh : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n) :
    ∀ f σ, (S.applyCtx Γ).ops.find? f = some σ → ∀ α ∈ σ.vars, α < m := by
  intro f σ hfind α hmem; simp [Subst.applyCtx, Map.find?_fmap] at hfind
  cases hq : Γ.ops.find? f with
  | none => simp [hq] at hfind
  | some σ₀ => simp [hq] at hfind; subst hfind; simp at hmem; exact Nat.lt_of_lt_of_le (hfresh f σ₀ hq α hmem) h

private theorem applyCtx_nodup_vars (S : Subst) (Γ : Ctx)
    (hnodup : ∀ x σ, Γ.vars.find? x = some σ → σ.vars.Nodup) :
    ∀ x σ, (S.applyCtx Γ).vars.find? x = some σ → σ.vars.Nodup := by
  intro x σ hfind; rw [Subst.applyCtx_vars_find?] at hfind
  cases hq : Γ.vars.find? x with
  | none => simp [hq] at hfind
  | some σ₀ => simp [hq] at hfind; subst hfind; simp; exact hnodup x σ₀ hq

private theorem applyCtx_nodup_ops (S : Subst) (Γ : Ctx)
    (hnodup : ∀ f σ, Γ.ops.find? f = some σ → σ.vars.Nodup) :
    ∀ f σ, (S.applyCtx Γ).ops.find? f = some σ → σ.vars.Nodup := by
  intro f σ hfind; simp [Subst.applyCtx, Map.find?_fmap] at hfind
  cases hq : Γ.ops.find? f with
  | none => simp [hq] at hfind
  | some σ₀ => simp [hq] at hfind; subst hfind; simp; exact hnodup f σ₀ hq

def Subst.noCapture (S : Subst) (vars : List Nat) : Prop :=
  (∀ α ∈ vars, α ∉ substFreeVars S) ∧ (∀ α ∈ vars, Map.find? S α = none)

---------------------------------------------------------------------
-- Helper lemmas for isInstanceOf_applyScheme
---------------------------------------------------------------------

private theorem List.map_id_of_mem {f : α → α} (l : List α) (h : ∀ a ∈ l, f a = a) :
    l.map f = l := by
  induction l with
  | nil => rfl
  | cons a rest ih => simp [h a (.head _), ih (fun b hb => h b (.tail _ hb))]

private theorem Ty.substVar_not_mem (α : Nat) (τ t : Ty) (h : α ∉ t.freeVars) :
    t.substVar α τ = t := by
  induction t using Ty.ind' with
  | hvar n => simp [Ty.freeVars] at h; simp [Ty.substVar]; omega
  | hcon name args ih =>
    simp only [Ty.substVar]; congr 1; simp
    have hfv : ∀ a ∈ args, α ∉ a.freeVars :=
      fun a ha hmem => h (by simp [Ty.freeVars]; exact ⟨a, ha, hmem⟩)
    induction args with
    | nil => rfl
    | cons a rest ihr =>
      simp; constructor
      · exact ih a (.head _) (hfv a (.head _))
      · exact ihr (fun b hb => ih b (.tail _ hb))
          (fun hmem => by
            apply h; simp [Ty.freeVars] at hmem ⊢
            obtain ⟨b, hb, hfvb⟩ := hmem
            exact Or.inr ⟨b, hb, Or.inr hb, hfvb⟩)
          (fun b hb => hfv b (.tail _ hb))

private theorem attach_map_attach_map (l : List Ty) (f g : Ty → Ty) :
    (l.attach.map (fun ⟨x, _⟩ => f x)).attach.map (fun ⟨x, _⟩ => g x) =
    l.attach.map (fun ⟨x, _⟩ => g (f x)) := by simp [List.map_map]

private theorem apply_substVar_comm (S : Subst) (α : Nat) (τ body : Ty)
    (hkey : Map.find? S α = none) (hrange : α ∉ substFreeVars S) :
    (S.apply body).substVar α (S.apply τ) = S.apply (body.substVar α τ) := by
  induction body using Ty.ind' with
  | hvar n =>
    by_cases hn : n = α
    · subst hn; simp [Ty.substVar, Subst.apply, hkey]
    · simp only [Ty.substVar, hn, ↓reduceIte]
      cases hq : Map.find? S n with
      | none => simp [Subst.apply, hq, Ty.substVar, hn]
      | some τ' =>
        simp only [Subst.apply, hq]
        exact Ty.substVar_not_mem α (S.apply τ) τ' (by
          intro hmem; apply hrange
          exact List.mem_flatMap.mpr ⟨τ', Map.find?_mem_values S hq, hmem⟩)
  | hcon name args ih =>
    simp only [Subst.apply, Ty.substVar]; congr 1
    rw [attach_map_attach_map args S.apply (fun t => t.substVar α (S.apply τ))]
    rw [attach_map_attach_map args (fun t => t.substVar α τ) S.apply]
    congr 1; ext ⟨a, ha⟩; simp; exact ih a ha

private theorem Subst.apply_ext (S₁ S₂ : Subst) (h : ∀ n, Map.find? S₁ n = Map.find? S₂ n) (t : Ty) :
    S₁.apply t = S₂.apply t := by
  induction t using Ty.ind' with
  | hvar n => simp [Subst.apply, h n]
  | hcon name args ih =>
    simp only [Subst.apply, List.attach_map_val]
    congr 1; exact List.map_congr_left (fun t ht => ih t ht)

private theorem filter_find_eq_self (S : Subst) (vars : List Nat)
    (hdom : ∀ α ∈ vars, Map.find? S α = none) (n : Nat) :
    Map.find? (S.filter (fun p => !decide (p.fst ∈ vars))) n = Map.find? S n := by
  induction S with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    have hdom' : ∀ α ∈ vars, Map.find? rest α = none := by
      intro α hα; have h := hdom α hα; simp only [Map.find?] at h
      split at h
      · contradiction
      · exact h
    have ih' := ih hdom'
    simp only [List.filter]
    by_cases hmem : k ∈ vars
    · simp [hmem]; rw [ih']
      have := hdom k hmem; simp only [Map.find?] at this ⊢
      split
      · contradiction
      · rfl
    · simp [hmem, Map.find?]
      split
      · rfl
      · exact ih'

private theorem applyScheme_open_comm (S : Subst) (σ : Scheme) (α : Nat) (τ : Ty)
    (hnocap : S.noCapture σ.vars) (hα : α ∈ σ.vars) :
    (S.applyScheme σ).open α (S.apply τ) = S.applyScheme (σ.open α τ) := by
  obtain ⟨hrange, hdom⟩ := hnocap
  simp only [Subst.applyScheme, Scheme.open, hα, ↓reduceIte]
  congr 1
  have hfilt1 := filter_find_eq_self S σ.vars hdom
  have hfilt2 := filter_find_eq_self S (σ.vars.removeAll [α])
    (fun β hβ => hdom β (by simp [List.removeAll] at hβ; exact hβ.1))
  rw [Subst.apply_ext _ S hfilt1, Subst.apply_ext _ S hfilt2]
  exact apply_substVar_comm S α τ σ.body (hdom α hα) (hrange α hα)

private theorem noCapture_open (S : Subst) (σ : Scheme) (α : Nat) (τ : Ty)
    (hnocap : S.noCapture σ.vars) :
    S.noCapture (σ.open α τ).vars := by
  obtain ⟨hrange, hdom⟩ := hnocap
  simp [Scheme.open]; split
  · exact ⟨fun β hβ => hrange β (by simp [List.removeAll] at hβ; exact hβ.1),
           fun β hβ => hdom β (by simp [List.removeAll] at hβ; exact hβ.1)⟩
  · exact ⟨hrange, hdom⟩

private theorem applyScheme_openAll_comm (S : Subst) (σ : Scheme) (subst : List (Nat × Ty))
    (hnocap : S.noCapture σ.vars) :
    (S.applyScheme σ).openAll (subst.map (fun (α, τ) => (α, S.apply τ))) =
    S.applyScheme (σ.openAll subst) := by
  induction subst generalizing σ with
  | nil => simp [Scheme.openAll]
  | cons p rest ih =>
    obtain ⟨α, τ⟩ := p
    simp only [List.map, Scheme.openAll, List.foldl]
    by_cases hα : α ∈ σ.vars
    · rw [applyScheme_open_comm S σ α τ hnocap hα]
      exact ih (σ.open α τ) (noCapture_open S σ α τ hnocap)
    · have : α ∉ (S.applyScheme σ).vars := by simp [Subst.applyScheme]; exact hα
      simp [Scheme.open, hα, this]
      exact ih σ hnocap

theorem Scheme.isInstanceOf_applyScheme (S : Subst) (σ : Scheme) (t : Ty)
    (h : σ.isInstanceOf t) (hnocap : S.noCapture σ.vars) :
    (S.applyScheme σ).isInstanceOf (S.apply t) := by
  obtain ⟨subst, hsubst⟩ := h
  exact ⟨subst.map (fun (α, τ) => (α, S.apply τ)), by
    rw [applyScheme_openAll_comm S σ subst hnocap, hsubst]
    simp [Subst.applyScheme_mono]⟩

---------------------------------------------------------------------
-- Helper: ctxCompat preserved by applyAExpr
---------------------------------------------------------------------

theorem AExpr.ctxCompat_applyAExpr (S : Subst) (Γ : Ctx) (ae : AExpr)
    (h : ae.ctxCompat Γ)
    (hnocap : ∀ x σ, Γ.vars.find? x = some σ → S.noCapture σ.vars)
    (hnocapOps : ∀ f σ, Γ.ops.find? f = some σ → S.noCapture σ.vars) :
    (S.applyAExpr ae).ctxCompat (S.applyCtx Γ) := by
  induction ae with
  | bvar _ => trivial
  | fvar t x =>
    obtain ⟨σ, hfind, hinst⟩ := h
    exact ⟨S.applyScheme σ, by rw [Subst.applyCtx_vars_find?, hfind]; rfl,
           Scheme.isInstanceOf_applyScheme S σ t hinst (hnocap x σ hfind)⟩
  | op t f =>
    obtain ⟨σ, hfind, hinst⟩ := h
    exact ⟨S.applyScheme σ, by simp [Subst.applyCtx, Map.find?_fmap, hfind],
           Scheme.isInstanceOf_applyScheme S σ t hinst (hnocapOps f σ hfind)⟩
  | const _ => trivial
  | app _ _ _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | abs _ _ ih => exact ih h
  | ite _ _ _ _ ihc iht ihf => exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | eq _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | quant _ _ _ ih => exact ih h

---------------------------------------------------------------------
-- varClose into a weaker context: after varClose k x, no fvar x
-- remains, so addVar x can be dropped
---------------------------------------------------------------------

theorem AExpr.ctxCompat_varClose_addVar (Γ : Ctx) (x : String) (σ : Scheme)
    (ae : AExpr) (k : Nat)
    (h : ae.ctxCompat (Γ.addVar x σ)) :
    (ae.varClose k x).ctxCompat Γ := by
  induction ae generalizing k with
  | bvar _ => trivial
  | fvar t y =>
    simp [AExpr.varClose, ctxCompat, Ctx.addVar] at *
    split
    · trivial
    · rename_i hne
      obtain ⟨σ', hfind, hinst⟩ := h
      rw [Map.find?_insert_ne _ _ _ _ (Ne.symm hne)] at hfind
      exact ⟨σ', hfind, hinst⟩
  | op _ _ => exact h
  | const _ => trivial
  | app _ _ _ _ ihf iha => exact ⟨ihf k h.1, iha k h.2⟩
  | abs _ _ ih => exact ih (k + 1) h
  | ite _ _ _ _ ihc iht ihf => exact ⟨ihc k h.1, iht k h.2.1, ihf k h.2.2⟩
  | eq _ _ _ iha ihb => exact ⟨iha k h.1, ihb k h.2⟩
  | quant _ _ _ ih => exact ih (k + 1) h

---------------------------------------------------------------------
-- Main theorem
---------------------------------------------------------------------

/-- All variables in a scheme body are either bound or ≥ n. -/
def Ctx.bodyFresh (Γ : Ctx) (n : Nat) : Prop :=
  (∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.body.freeVars, α ∈ σ.vars ∨ n ≤ α) ∧
  (∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.body.freeVars, α ∈ σ.vars ∨ n ≤ α)

/-- Substitution only involves variables ≥ n. -/
def Subst.freshFrom (S : Subst) (n : Nat) : Prop :=
  (∀ α, S.find? α ≠ none → n ≤ α) ∧ (∀ α ∈ substFreeVars S, n ≤ α)

private theorem freshFrom_id (n : Nat) : Subst.freshFrom Subst.id n :=
  ⟨fun _ h => absurd rfl h, fun _ h => by simp [Subst.id, substFreeVars, Map.values] at h⟩

private theorem freshFrom_mono (S : Subst) {m n : Nat} (h : S.freshFrom m) (hmn : n ≤ m) :
    S.freshFrom n :=
  ⟨fun α hα => Nat.le_trans hmn (h.1 α hα), fun α hα => Nat.le_trans hmn (h.2 α hα)⟩

private theorem mem_values_of_find {S : Subst} {k : Nat} {τ : Ty} (h : S.find? k = some τ) :
    τ ∈ S.values := by
  induction S with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    simp [Map.find?] at h; simp [Map.values]
    split at h
    · cases h; left; subst_vars; rfl
    · right; exact ih h

private theorem apply_not_mem_freeVars (S : Subst) (t : Ty) (α : Nat)
    (ht : α ∉ t.freeVars) (hS : α ∉ substFreeVars S) :
    α ∉ (S.apply t).freeVars := by
  induction t using Ty.ind' with
  | hvar k =>
    simp [Ty.freeVars] at ht; simp [Subst.apply]
    cases hfind : S.find? k with
    | none => simp [Ty.freeVars]; exact ht
    | some τ => intro hα; exact hS (List.mem_flatMap.mpr ⟨τ, mem_values_of_find hfind, hα⟩)
  | hcon name args ih =>
    simp only [Subst.apply, Ty.freeVars] at *; intro hα
    simp only [List.mem_flatMap] at hα
    obtain ⟨⟨_, ht'prop⟩, _, hα'⟩ := hα
    simp only [List.mem_map] at ht'prop
    obtain ⟨⟨t, htmem⟩, _, rfl⟩ := ht'prop
    exact ih t htmem (fun h => ht (List.mem_flatMap.mpr ⟨⟨t, htmem⟩, List.mem_attach _ _, h⟩)) hα'

private theorem apply_freeVars_ge (S : Subst) (t : Ty) (n : Nat)
    (ht : ∀ α ∈ t.freeVars, n ≤ α) (hS : ∀ α ∈ substFreeVars S, n ≤ α) :
    ∀ α ∈ (S.apply t).freeVars, n ≤ α := by
  induction t using Ty.ind' with
  | hvar k =>
    simp [Ty.freeVars] at ht; simp [Subst.apply]
    cases hfind : S.find? k with
    | none => simp [Ty.freeVars]; exact ht
    | some τ => intro α hα; apply hS; simp [substFreeVars]; exact ⟨τ, mem_values_of_find hfind, hα⟩
  | hcon name args ih =>
    simp only [Subst.apply, Ty.freeVars]; intro α hα
    simp only [List.mem_flatMap] at hα
    obtain ⟨⟨_, ht'prop⟩, _, hα'⟩ := hα
    simp only [List.mem_map] at ht'prop
    obtain ⟨⟨t, htmem⟩, _, rfl⟩ := ht'prop
    apply ih t htmem
    · intro β hβ; apply ht; simp only [Ty.freeVars, List.mem_flatMap]
      exact ⟨⟨t, htmem⟩, List.mem_attach _ _, hβ⟩
    · exact hα'

private theorem values_mem_append' {τ : β} : ∀ (m₁ : Map α β) (m₂ : Map α β),
    τ ∈ Map.values (m₁ ++ m₂) → τ ∈ Map.values m₁ ∨ τ ∈ Map.values m₂
  | [], _, h => .inr h
  | (_, b) :: rest, m₂, h => by
    simp only [Map.values] at h ⊢
    cases h with
    | head => exact .inl (.head _)
    | tail _ h => exact (values_mem_append' rest m₂ h).imp (.tail _ ·) id

private theorem values_mem_fmap {τ : γ} {f : β → γ} : ∀ (m : Map α β),
    τ ∈ Map.values (Map.fmap f m) → ∃ v, v ∈ Map.values m ∧ f v = τ
  | [], h => by simp [Map.fmap, Map.values] at h
  | (_, b) :: rest, h => by
    simp only [Map.fmap, List.map_cons, Map.values] at h
    cases h with
    | head => exact ⟨b, .head _, rfl⟩
    | tail _ h => obtain ⟨v, hv, rfl⟩ := values_mem_fmap rest h; exact ⟨v, .tail _ hv, rfl⟩

private theorem freshFrom_compose (S₂ S₁ : Subst) (n : Nat)
    (h₁ : S₁.freshFrom n) (h₂ : S₂.freshFrom n) :
    (S₂.compose S₁).freshFrom n := by
  obtain ⟨hd₁, hr₁⟩ := h₁; obtain ⟨hd₂, hr₂⟩ := h₂
  constructor
  · intro α hne
    simp [Subst.compose] at hne; rw [Map.find?_append'] at hne
    cases hfm : Map.find? (Map.fmap (Subst.apply S₂) S₁) α with
    | some τ => rw [Map.find?_fmap'] at hfm; cases hf₁ : S₁.find? α with
      | none => simp [hf₁] at hfm
      | some τ₁ => exact hd₁ α (by simp [hf₁])
    | none => simp [hfm, Option.or] at hne; exact hd₂ α hne
  · intro α hmem
    simp only [substFreeVars] at hmem; rw [List.mem_flatMap] at hmem
    obtain ⟨τ, hτmem, hα⟩ := hmem
    simp only [Subst.compose] at hτmem
    rcases values_mem_append' _ _ hτmem with h | h
    · obtain ⟨v, hv, rfl⟩ := values_mem_fmap _ h
      exact apply_freeVars_ge S₂ v n
        (fun β hβ => hr₁ β (List.mem_flatMap.mpr ⟨v, hv, hβ⟩)) hr₂ α hα
    · exact hr₂ α (List.mem_flatMap.mpr ⟨τ, h, hα⟩)

private theorem freshFrom_unify {s t : Ty} {S : Subst} {n : Nat} (h : unify s t = .ok S)
    (hs : ∀ α ∈ s.freeVars, n ≤ α) (ht : ∀ α ∈ t.freeVars, n ≤ α) :
    S.freshFrom n := by
  obtain ⟨hdom, hrange⟩ := unify_vars h
  constructor
  · intro α hne
    have := hdom α hne; rw [List.mem_append] at this
    rcases this with h | h; exact hs α h; exact ht α h
  · intro α hmem
    have := hrange α hmem; rw [List.mem_append] at this
    rcases this with h | h; exact hs α h; exact ht α h

private theorem noCapture_of_freshFrom (S : Subst) (n : Nat) (vars : List Nat)
    (hfresh : S.freshFrom n) (hvars : ∀ α ∈ vars, α < n) :
    S.noCapture vars := by
  constructor
  · intro α hα hmem; exact absurd (hfresh.2 α hmem) (Nat.not_le.mpr (hvars α hα))
  · intro α hα; cases hq : Map.find? S α with
    | none => rfl
    | some τ => exact absurd (hfresh.1 α (by simp [hq])) (Nat.not_le.mpr (hvars α hα))

private theorem noCapture_compose (S₂ S₁ : Subst) (vars : List Nat)
    (h₁ : S₁.noCapture vars) (h₂ : S₂.noCapture vars) :
    (S₂.compose S₁).noCapture vars := by
  obtain ⟨hr₁, hd₁⟩ := h₁; obtain ⟨hr₂, hd₂⟩ := h₂
  constructor
  · intro α hα hmem
    simp only [substFreeVars] at hmem; rw [List.mem_flatMap] at hmem
    obtain ⟨τ, hτmem, hα'⟩ := hmem
    simp only [Subst.compose] at hτmem
    rcases values_mem_append' _ _ hτmem with h | h
    · obtain ⟨v, hv, rfl⟩ := values_mem_fmap _ h
      exact apply_not_mem_freeVars S₂ v α
        (fun hv' => hr₁ α hα (List.mem_flatMap.mpr ⟨v, hv, hv'⟩))
        (hr₂ α hα) hα'
    · exact hr₂ α hα (List.mem_flatMap.mpr ⟨τ, h, hα'⟩)
  · intro α hα
    simp [Subst.compose]; rw [Map.find?_append', Map.find?_fmap', hd₁ α hα, hd₂ α hα]; rfl

private theorem applyScheme_eq_of_noCapture (S : Subst) (σ : Scheme)
    (hnocap : S.noCapture σ.vars) :
    S.applyScheme σ = ⟨σ.vars, S.apply σ.body⟩ := by
  simp only [Subst.applyScheme]; congr 1
  exact Subst.apply_ext _ S (filter_find_eq_self S σ.vars hnocap.2) σ.body

private theorem applyScheme_compose_of_noCapture (S₂ S₁ : Subst) (σ : Scheme)
    (h₁ : S₁.noCapture σ.vars) (h₂ : S₂.noCapture σ.vars) :
    (S₂.compose S₁).applyScheme σ = S₂.applyScheme (S₁.applyScheme σ) := by
  rw [applyScheme_eq_of_noCapture _ _ (noCapture_compose S₂ S₁ _ h₁ h₂),
      applyScheme_eq_of_noCapture S₁ _ h₁,
      applyScheme_eq_of_noCapture S₂ ⟨σ.vars, S₁.apply σ.body⟩ (by simp [Subst.noCapture]; exact h₂)]
  simp [Subst.apply_compose]

-- applyCtx_compose: uses List.Mem hypotheses because fmap operates on all entries.
private theorem applyCtx_compose_of_noCapture (S₂ S₁ : Subst) (Γ : Ctx) (n : Nat)
    (hfV : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < n)
    (hfO : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < n)
    (h₁ : S₁.freshFrom n) (h₂ : S₂.freshFrom n) :
    (S₂.compose S₁).applyCtx Γ = S₂.applyCtx (S₁.applyCtx Γ) := by
  simp only [Subst.applyCtx, Map.fmap_fmap]; congr 1
  · apply Map.fmap_congr; intro ⟨x, σ⟩ hmem
    exact applyScheme_compose_of_noCapture S₂ S₁ σ
      (noCapture_of_freshFrom S₁ n σ.vars h₁ (hfV _ hmem))
      (noCapture_of_freshFrom S₂ n σ.vars h₂ (hfV _ hmem))
  · apply Map.fmap_congr; intro ⟨f, σ⟩ hmem
    exact applyScheme_compose_of_noCapture S₂ S₁ σ
      (noCapture_of_freshFrom S₁ n σ.vars h₁ (hfO _ hmem))
      (noCapture_of_freshFrom S₂ n σ.vars h₂ (hfO _ hmem))

---------------------------------------------------------------------
-- W_freshFrom: substitution produced by W is fresh
---------------------------------------------------------------------

private theorem apply_bodyFresh (S : Subst) (t : Ty) (vars : List Nat) (n : Nat)
    (hbody : ∀ α ∈ t.freeVars, α ∈ vars ∨ n ≤ α)
    (hfresh : S.freshFrom n) (hnc : S.noCapture vars) :
    ∀ α ∈ (S.apply t).freeVars, α ∈ vars ∨ n ≤ α := by
  intro α hmem
  by_cases h : n ≤ α
  · exact .inr h
  · have hlt : α < n := Nat.lt_of_not_le h
    have hnotrange : α ∉ substFreeVars S := fun hmem' => absurd (hfresh.2 α hmem') (Nat.not_le.mpr hlt)
    by_cases ht : α ∈ t.freeVars
    · rcases hbody α ht with hv | hge
      · exact .inl hv
      · exact absurd hge (Nat.not_le.mpr hlt)
    · exact absurd hmem (apply_not_mem_freeVars S t α ht hnotrange)

private theorem bodyFresh_applyCtx (S : Subst) (Γ : Ctx) (n : Nat)
    (hbody : Γ.bodyFresh n) (hfresh : S.freshFrom n)
    (hncV : ∀ x σ, Γ.vars.find? x = some σ → S.noCapture σ.vars)
    (hncO : ∀ f σ, Γ.ops.find? f = some σ → S.noCapture σ.vars) :
    (S.applyCtx Γ).bodyFresh n := by
  constructor
  · intro z σ' hfind α hmem
    rw [Subst.applyCtx_vars_find?] at hfind
    cases hq : Γ.vars.find? z with
    | none => simp [hq] at hfind
    | some σ₀ =>
      simp [hq] at hfind; subst hfind
      simp only [Subst.applyScheme] at hmem
      rw [Subst.apply_ext _ S (filter_find_eq_self S σ₀.vars (hncV z σ₀ hq).2)] at hmem
      exact apply_bodyFresh S σ₀.body σ₀.vars n (hbody.1 z σ₀ hq) hfresh (hncV z σ₀ hq) α hmem
  · intro z σ' hfind α hmem
    simp [Subst.applyCtx, Map.find?_fmap] at hfind
    cases hq : Γ.ops.find? z with
    | none => simp [hq] at hfind
    | some σ₀ =>
      simp [hq] at hfind; subst hfind
      simp only [Subst.applyScheme] at hmem
      rw [Subst.apply_ext _ S (filter_find_eq_self S σ₀.vars (hncO z σ₀ hq).2)] at hmem
      exact apply_bodyFresh S σ₀.body σ₀.vars n (hbody.2 z σ₀ hq) hfresh (hncO z σ₀ hq) α hmem

private theorem freeVars_arrow (a b : Ty) :
    (Ty.arrow a b).freeVars = a.freeVars ++ b.freeVars := by
  simp only [Ty.arrow, Ty.freeVars, List.attach_cons, List.flatMap_cons, List.attach_nil]
  simp [List.flatMap]

private theorem freeVars_bool : Ty.bool.freeVars = [] := by
  simp [Ty.bool, Ty.freeVars, List.attach_nil, List.flatMap]

-- Generalized apply_freeVars: only unmapped vars need to be ≥ m
private theorem apply_freeVars_ge' (S : Subst) (t : Ty) (m : Nat)
    (ht : ∀ α ∈ t.freeVars, S.find? α = none → m ≤ α)
    (hS : ∀ α ∈ substFreeVars S, m ≤ α) :
    ∀ α ∈ (S.apply t).freeVars, m ≤ α := by
  induction t using Ty.ind' with
  | hvar k =>
    simp [Ty.freeVars] at ht; simp [Subst.apply]
    cases hfind : S.find? k with
    | none => simp [Ty.freeVars]; exact ht hfind
    | some τ =>
      intro α hα; apply hS
      simp only [substFreeVars, List.mem_flatMap]
      exact ⟨τ, mem_values_of_find hfind, hα⟩
  | hcon name args ih =>
    simp only [Subst.apply, Ty.freeVars]; intro α hα
    simp only [List.mem_flatMap] at hα
    obtain ⟨⟨_, ht'prop⟩, _, hα'⟩ := hα
    simp only [List.mem_map] at ht'prop
    obtain ⟨⟨t, htmem⟩, _, rfl⟩ := ht'prop
    apply ih t htmem
    · intro β hβ hf; apply ht β _ hf
      simp only [Ty.freeVars, List.mem_flatMap]
      exact ⟨⟨t, htmem⟩, List.mem_attach _ _, hβ⟩
    · exact hα'

private theorem mapIdx_find_some {vars : List Nat} {n k : Nat}
    (h : k ∈ vars) :
    ∃ τ, Map.find? (vars.mapIdx fun i v => (v, Ty.var (n + i))) k = some τ := by
  induction vars generalizing n with
  | nil => cases h
  | cons v vs ih =>
    simp only [List.mapIdx_cons, Map.find?]
    by_cases heq : v = k
    · exact ⟨Ty.var n, by simp [heq]⟩
    · simp [heq]
      have hni : k ∈ vs := by cases h with | head => exact absurd rfl heq | tail _ h => exact h
      have : (fun i v => ((v, Ty.var (n + (i + 1))) : Nat × Ty)) = (fun i v => (v, Ty.var ((n + 1) + i))) := by
        funext i v; simp; omega
      rw [this]; exact ih hni

private theorem mapIdx_values_freeVars {vars : List Nat} {n : Nat} {τ : Ty}
    (h : List.Mem τ (Map.values (vars.mapIdx fun i v => (v, Ty.var (n + i))))) :
    ∀ β ∈ τ.freeVars, n ≤ β := by
  induction vars generalizing n with
  | nil => simp only [List.mapIdx] at h; contradiction
  | cons v vs ih =>
    simp only [List.mapIdx_cons, Map.values] at h
    cases h with
    | head => intro β hβ; simp [Ty.freeVars] at hβ; omega
    | tail _ hmem =>
      have : (fun i v => ((v, Ty.var (n + (i + 1))) : Nat × Ty)) = (fun i v => (v, Ty.var ((n + 1) + i))) := by
        funext i v; simp; omega
      rw [this] at hmem; intro β hβ; have := ih hmem β hβ; omega

theorem instantiate_freeVars_ge (σ : Scheme) (n m : Nat)
    (hfresh : ∀ α ∈ σ.vars, α < n)
    (hbody : ∀ α ∈ σ.body.freeVars, α ∈ σ.vars ∨ m ≤ α)
    (hm : m ≤ n) :
    ∀ α ∈ (σ.instantiate n).1.freeVars, m ≤ α := by
  simp only [Scheme.instantiate]
  apply apply_freeVars_ge'
  · intro α hα hfind
    have : α ∉ σ.vars := fun hmem => by
      obtain ⟨τ, hτ⟩ := mapIdx_find_some hmem; rw [hτ] at hfind; simp at hfind
    exact (hbody α hα).elim (fun h => absurd h this) id
  · intro α hα
    simp only [substFreeVars, List.mem_flatMap] at hα
    obtain ⟨τ, hτmem, hαfv⟩ := hα
    exact Nat.le_trans hm (mapIdx_values_freeVars hτmem α hαfv)

theorem W_freshFrom
    {m n : Nat} {Γ : Ctx} {e : Expr} {S : Subst} {ae : AExpr} {n' : Nat}
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m)
    (hbody : Γ.bodyFresh m)
    (hm : m ≤ n)
    (h : W Γ e n = .ok (S, ae, n')) :
    S.freshFrom m ∧ (∀ α ∈ ae.tyOf.freeVars, m ≤ α) := by
  fun_induction W Γ e n generalizing S ae n' m with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hσ
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfind : Γ.vars.find? x = some σ := by
      cases hq : Γ.vars.find? x with
      | none => simp [hq, Option.elim] at hσ
      | some v => simp [hq, Option.elim] at hσ; exact congrArg _ hσ
    exact ⟨freshFrom_id m, instantiate_freeVars_ge σ n m
      (fun α hα => Nat.lt_of_lt_of_le (hfreshVars x σ hfind α hα) hm)
      (hbody.1 x σ hfind) hm⟩
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hσ
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfind : Γ.ops.find? f = some σ := by
      cases hq : Γ.ops.find? f with
      | none => simp [hq, Option.elim] at hσ
      | some v => simp [hq, Option.elim] at hσ; exact congrArg _ hσ
    exact ⟨freshFrom_id m, instantiate_freeVars_ge σ n m
      (fun α hα => Nat.lt_of_lt_of_le (hfreshOps f σ hfind α hα) hm)
      (hbody.2 f σ hfind) hm⟩
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨freshFrom_id m, fun α h => by cases c <;> simp [AExpr.tyOf, Ty.bool, Ty.int, Ty.freeVars] at h⟩
  | case4 Γ n body α => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfreshVars' : ∀ y σ, (Γ.addVar x (.mono α)).vars.find? y = some σ → ∀ β ∈ σ.vars, β < m := by
      intro y σ hfind β hmem; simp [Ctx.addVar] at hfind
      by_cases hyx : x = y
      · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind; simp at hmem
      · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hfreshVars y σ hfind β hmem
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono α)).ops.find? f = some σ → ∀ β ∈ σ.vars, β < m := by
      intro f σ hfind β hmem; simp [Ctx.addVar] at hfind; exact hfreshOps f σ hfind β hmem
    have hbody' : (Γ.addVar x (.mono α)).bodyFresh m := by
      constructor
      · intro y σ hfind β hmem; simp [Ctx.addVar] at hfind
        by_cases hyx : x = y
        · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind
          show β ∈ ([] : List Nat) ∨ m ≤ β
          simp only [List.not_mem_nil, false_or]
          have : β ∈ (Ty.var n).freeVars := hmem
          simp [Ty.freeVars] at this; subst this; exact hm
        · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hbody.1 y σ hfind β hmem
      · intro f σ hfind β hmem; simp [Ctx.addVar] at hfind; exact hbody.2 f σ hfind β hmem
    have ⟨hf₁, hty₁⟩ := ih hfreshVars' hfreshOps' hbody' (Nat.le_succ_of_le hm) hv₁
    constructor
    · exact hf₁
    · -- tyOf = Ty.arrow (S.apply α) ae₁.tyOf
      intro β hmem; simp [AExpr.tyOf] at hmem
      rw [freeVars_arrow] at hmem; rw [List.mem_append] at hmem
      rcases hmem with h | h
      · exact apply_freeVars_ge S α m (fun γ hγ => by
          have : γ ∈ (Ty.var n).freeVars := hγ
          simp [Ty.freeVars] at this; subst this; exact hm) hf₁.2 β h
      · exact hty₁ β h
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only at hv₂ hS₃
    have hn₁ := W_n_le hv₁
    have ⟨hf₁, hty₁⟩ := ih₁ hfreshVars hfreshOps hbody hm hv₁
    have hnc₁V := fun x σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshVars x σ h)
    have hnc₁O := fun f σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshOps f σ h)
    have hbody₂ := bodyFresh_applyCtx S₁ Γ m hbody hf₁ hnc₁V hnc₁O
    have ⟨hf₂, hty₂⟩ := ih₂ S₁ n₁
      (applyCtx_fresh_vars S₁ Γ m m (Nat.le_refl m) hfreshVars)
      (applyCtx_fresh_ops S₁ Γ m m (Nat.le_refl m) hfreshOps)
      hbody₂ (Nat.le_trans hm hn₁) hv₂
    have hn₂ := W_n_le hv₂
    have hunifL := apply_freeVars_ge S₂ ae₁.tyOf m hty₁ hf₂.2
    have hunifR : ∀ α ∈ (Ty.arrow ae₂.tyOf (Ty.var n₂)).freeVars, m ≤ α := by
      intro α hmem; rw [freeVars_arrow] at hmem; rw [List.mem_append] at hmem
      rcases hmem with h | h
      · exact hty₂ α h
      · simp [Ty.freeVars] at h; omega
    have hf₃ := freshFrom_unify hS₃ hunifL hunifR
    constructor
    · exact freshFrom_compose S₃ (S₂.compose S₁) m (freshFrom_compose S₂ S₁ m hf₁ hf₂) hf₃
    · -- The result AExpr is .app fnTy argTy ... where fnTy = S₃.apply (S₂.apply ae₁.tyOf)
      -- By unify_sound, fnTy = S₃.apply (.arrow ae₂.tyOf (Ty.var n₂)) = .arrow ... (S₃.apply (Ty.var n₂))
      -- So tyOf extracts S₃.apply (Ty.var n₂) from the arrow
      have hunif := unify_sound hS₃
      -- All free vars of fnTy are ≥ m
      have hfnTy : ∀ α ∈ (S₃.apply (S₂.apply ae₁.tyOf)).freeVars, m ≤ α :=
        apply_freeVars_ge S₃ (S₂.apply ae₁.tyOf) m hunifL hf₃.2
      -- tyOf of .app fnTy ... extracts a subterm of fnTy, so its free vars ⊆ fnTy.freeVars
      -- We use the fact that after unification, fnTy is an arrow
      intro α hmem
      -- hmem : α ∈ (AExpr.tyOf (.app fnTy argTy ...)).freeVars
      -- = α ∈ (match fnTy with | .con "→" [_, r] => r | t => t).freeVars
      -- Since fnTy = S₃.apply (.arrow ae₂.tyOf (Ty.var n₂)), we can rewrite
      have : AExpr.tyOf (.app (S₃.apply (S₂.apply ae₁.tyOf)) (S₃.apply ae₂.tyOf)
          (S₃.applyAExpr (S₂.applyAExpr ae₁)) (S₃.applyAExpr ae₂)) =
        AExpr.tyOf (.app (S₃.apply (ae₂.tyOf.arrow (Ty.var n₂))) (S₃.apply ae₂.tyOf)
          (S₃.applyAExpr (S₂.applyAExpr ae₁)) (S₃.applyAExpr ae₂)) := by rw [hunif]
      rw [this] at hmem; clear this
      rw [Subst.apply_arrow] at hmem; simp only [AExpr.tyOf, Ty.arrow] at hmem
      exact apply_freeVars_ge S₃ (Ty.var n₂) m (fun β hβ => by simp [Ty.freeVars] at hβ; omega) hf₃.2 α hmem
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ S₂ hS₂ _ v₃ hv₃ _ v₄ hv₄
    obtain ⟨S₁, aec, n₁⟩ := v₁; obtain ⟨S₃, aet, n₂⟩ := v₃; obtain ⟨S₄, aef, n₃⟩ := v₄
    dsimp only at hv₃ hv₄ hS₂
    split at h <;> try contradiction
    rename_i S₅ hS₅; dsimp only at hS₅
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hn₁ := W_n_le hv₁
    have ⟨hf₁, hty_c⟩ := ihc hfreshVars hfreshOps hbody hm hv₁
    have hf₂ : S₂.freshFrom m := freshFrom_unify hS₂ hty_c (fun α h => by simp [freeVars_bool] at h)
    have hf₂₁ := freshFrom_compose S₂ S₁ m hf₁ hf₂
    have hnc₂₁V := fun x σ h => noCapture_of_freshFrom (S₂.compose S₁) m σ.vars hf₂₁ (hfreshVars x σ h)
    have hnc₂₁O := fun f σ h => noCapture_of_freshFrom (S₂.compose S₁) m σ.vars hf₂₁ (hfreshOps f σ h)
    have hbody₂₁ := bodyFresh_applyCtx (S₂.compose S₁) Γ m hbody hf₂₁ hnc₂₁V hnc₂₁O
    have hfV₂₁ := applyCtx_fresh_vars (S₂.compose S₁) Γ m m (Nat.le_refl m) hfreshVars
    have hfO₂₁ := applyCtx_fresh_ops (S₂.compose S₁) Γ m m (Nat.le_refl m) hfreshOps
    have ⟨hf₃, hty_t⟩ := iht S₁ n₁ S₂ hfV₂₁ hfO₂₁ hbody₂₁ (Nat.le_trans hm hn₁) hv₃
    have hn₂ := W_n_le hv₃
    have hf₃₂₁ := freshFrom_compose S₃ (S₂.compose S₁) m hf₂₁ hf₃
    have hnc₃₂₁V := fun x σ h => noCapture_of_freshFrom (S₃.compose (S₂.compose S₁)) m σ.vars hf₃₂₁ (hfreshVars x σ h)
    have hnc₃₂₁O := fun f σ h => noCapture_of_freshFrom (S₃.compose (S₂.compose S₁)) m σ.vars hf₃₂₁ (hfreshOps f σ h)
    have hbody₃₂₁ := bodyFresh_applyCtx (S₃.compose (S₂.compose S₁)) Γ m hbody hf₃₂₁ hnc₃₂₁V hnc₃₂₁O
    have hfV₃₂₁ := applyCtx_fresh_vars (S₃.compose (S₂.compose S₁)) Γ m m (Nat.le_refl m) hfreshVars
    have hfO₃₂₁ := applyCtx_fresh_ops (S₃.compose (S₂.compose S₁)) Γ m m (Nat.le_refl m) hfreshOps
    have ⟨hf₄, hty_f⟩ := ihf S₁ S₂ S₃ n₂ hfV₃₂₁ hfO₃₂₁ hbody₃₂₁ (Nat.le_trans (Nat.le_trans hm hn₁) hn₂) hv₄
    have hunifL₅ := apply_freeVars_ge S₄ aet.tyOf m hty_t hf₄.2
    have hf₅ := freshFrom_unify hS₅ hunifL₅ hty_f
    constructor
    · exact freshFrom_compose S₅ (S₄.compose (S₃.compose (S₂.compose S₁))) m
        (freshFrom_compose S₄ (S₃.compose (S₂.compose S₁)) m hf₃₂₁ hf₄) hf₅
    · intro α hmem; simp [AExpr.tyOf] at hmem
      exact apply_freeVars_ge S₅ aef.tyOf m hty_f hf₅.2 α hmem
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only at hv₂ hS₃
    have hn₁ := W_n_le hv₁
    have ⟨hf₁, hty₁⟩ := ih₁ hfreshVars hfreshOps hbody hm hv₁
    have hnc₁V := fun x σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshVars x σ h)
    have hnc₁O := fun f σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshOps f σ h)
    have hbody₂ := bodyFresh_applyCtx S₁ Γ m hbody hf₁ hnc₁V hnc₁O
    have ⟨hf₂, hty₂⟩ := ih₂ S₁ n₁
      (applyCtx_fresh_vars S₁ Γ m m (Nat.le_refl m) hfreshVars)
      (applyCtx_fresh_ops S₁ Γ m m (Nat.le_refl m) hfreshOps)
      hbody₂ (Nat.le_trans hm hn₁) hv₂
    have hunifL := apply_freeVars_ge S₂ ae₁.tyOf m hty₁ hf₂.2
    have hf₃ := freshFrom_unify hS₃ hunifL hty₂
    constructor
    · exact freshFrom_compose S₃ (S₂.compose S₁) m (freshFrom_compose S₂ S₁ m hf₁ hf₂) hf₃
    · -- tyOf of .eq is Ty.bool, which has no free vars
      intro α hmem; simp [AExpr.tyOf, freeVars_bool] at hmem
  | case8 Γ n k body => -- quant
    rename_i α x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ S₂ hS₂
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; dsimp only at hS₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfreshVars' : ∀ y σ, (Γ.addVar x (.mono α)).vars.find? y = some σ → ∀ β ∈ σ.vars, β < m := by
      intro y σ hfind β hmem; simp [Ctx.addVar] at hfind
      by_cases hyx : x = y
      · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind; simp at hmem
      · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hfreshVars y σ hfind β hmem
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono α)).ops.find? f = some σ → ∀ β ∈ σ.vars, β < m := by
      intro f σ hfind β hmem; simp [Ctx.addVar] at hfind; exact hfreshOps f σ hfind β hmem
    have hbody' : (Γ.addVar x (.mono α)).bodyFresh m := by
      constructor
      · intro y σ hfind β hmem; simp [Ctx.addVar] at hfind
        by_cases hyx : x = y
        · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind
          show β ∈ ([] : List Nat) ∨ m ≤ β; simp only [List.not_mem_nil, false_or]
          have : β ∈ (Ty.var n).freeVars := hmem; simp [Ty.freeVars] at this; subst this; exact hm
        · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hbody.1 y σ hfind β hmem
      · intro f σ hfind β hmem; simp [Ctx.addVar] at hfind; exact hbody.2 f σ hfind β hmem
    have ⟨hf₁, hty₁⟩ := ih hfreshVars' hfreshOps' hbody' (Nat.le_succ_of_le hm) hv₁
    have hf₂ : S₂.freshFrom m := freshFrom_unify hS₂ hty₁ (fun β h => by simp [freeVars_bool] at h)
    constructor
    · exact freshFrom_compose S₂ S₁ m hf₁ hf₂
    · -- tyOf of .quant is Ty.bool, which has no free vars
      intro β hmem; simp [AExpr.tyOf, freeVars_bool] at hmem
  | case9 => contradiction

-- Helper: if S is fresh from n and Γ has all scheme vars < n, then
-- S.noCapture holds for any scheme in any applyCtx of Γ.
private theorem noCapture_of_applyCtx (S T : Subst) (Γ : Ctx) (m : Nat)
    (hfresh : S.freshFrom m)
    (hfV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m)
    (hfO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m) :
    (∀ x σ, (T.applyCtx Γ).vars.find? x = some σ → S.noCapture σ.vars) ∧
    (∀ f σ, (T.applyCtx Γ).ops.find? f = some σ → S.noCapture σ.vars) := by
  constructor
  · intro x σ h; rw [Subst.applyCtx_vars_find?] at h
    cases hq : Γ.vars.find? x with
    | none => simp [hq] at h
    | some σ₀ => simp [hq] at h; subst h; simp only [Subst.applyScheme_vars]; exact noCapture_of_freshFrom S m σ₀.vars hfresh (hfV x σ₀ hq)
  · intro f σ h; simp [Subst.applyCtx, Map.find?_fmap] at h
    cases hq : Γ.ops.find? f with
    | none => simp [hq] at h
    | some σ₀ => simp [hq] at h; subst h; simp only [Subst.applyScheme_vars]; exact noCapture_of_freshFrom S m σ₀.vars hfresh (hfO f σ₀ hq)

private theorem mem_insert_of_mem {m : Map String β} {k : String} {v : β} {p : String × β}
    (h : List.Mem p (m.insert k v)) : p = (k, v) ∨ List.Mem p m := by
  induction m with
  | nil => simp only [Map.insert] at h; cases h with | head => exact .inl rfl | tail _ h => nomatch h
  | cons hd tl ih =>
    simp only [Map.insert] at h; split at h
    · cases h with | head => exact .inl rfl | tail _ h => exact .inr (.tail _ h)
    · cases h with | head => exact .inr (.head _) | tail _ h =>
        rcases ih h with rfl | hmem; exact .inl rfl; exact .inr (.tail _ hmem)

private theorem freshVarsAll_applyCtx (S : Subst) (Γ : Ctx) (m : Nat)
    (hV : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < m)
    (hO : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < m) :
    (∀ (p : String × Scheme), List.Mem p (S.applyCtx Γ).vars → ∀ α ∈ p.2.vars, α < m) ∧
    (∀ (p : String × Scheme), List.Mem p (S.applyCtx Γ).ops → ∀ α ∈ p.2.vars, α < m) := by
  simp only [Subst.applyCtx, Map.fmap]
  constructor <;> intro p hp α hα <;> {
    obtain ⟨⟨k, σ⟩, hmem, rfl⟩ := List.mem_map.mp hp
    simp [Subst.applyScheme] at hα
    first | exact hV _ hmem α hα | exact hO _ hmem α hα
  }

private theorem freshVarsAll_addVar_mono (Γ : Ctx) (x : String) (τ : Ty) (m : Nat)
    (hV : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < m)
    (hO : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < m) :
    (∀ (p : String × Scheme), List.Mem p (Γ.addVar x (.mono τ)).vars → ∀ α ∈ p.2.vars, α < m) ∧
    (∀ (p : String × Scheme), List.Mem p (Γ.addVar x (.mono τ)).ops → ∀ α ∈ p.2.vars, α < m) := by
  constructor
  · intro p hp α hα; rcases mem_insert_of_mem hp with rfl | hmem
    · simp [Scheme.mono] at hα
    · exact hV p hmem α hα
  · exact hO

theorem W_ctxCompat
    {m : Nat}
    (hfreshVarsAll : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < m)
    (hfreshOpsAll : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < m)
    (hbodyFresh : Γ.bodyFresh m)
    (hm : m ≤ n)
    (hnodupVars : ∀ x σ, Γ.vars.find? x = some σ → σ.vars.Nodup)
    (hnodupOps : ∀ f σ, Γ.ops.find? f = some σ → σ.vars.Nodup)
    (h : W Γ e n = .ok (S, ae, n')):
    ae.ctxCompat (S.applyCtx Γ) := by
  fun_induction W Γ e n generalizing S ae n' m with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hσ
    simp only [Except.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.ctxCompat, Subst.applyCtx_id]
    have hfind : Γ.vars.find? x = some σ := by
      cases hq : Γ.vars.find? x with
      | none => simp [hq, Option.elim] at hσ
      | some v => simp [hq, Option.elim] at hσ; exact congrArg _ hσ
    exact ⟨σ, hfind, Scheme.instantiate_isInstanceOf σ n
      (fun α hα => Nat.lt_of_lt_of_le (hfreshVarsAll (x, σ) (Map.find?_mem _ hfind) α hα) hm) (hnodupVars x σ hfind)⟩
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hσ
    simp only [Except.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.ctxCompat, Subst.applyCtx_id]
    have hfind : Γ.ops.find? f = some σ := by
      cases hq : Γ.ops.find? f with
      | none => simp [hq, Option.elim] at hσ
      | some v => simp [hq, Option.elim] at hσ; exact congrArg _ hσ
    exact ⟨σ, hfind, Scheme.instantiate_isInstanceOf σ n
      (fun α hα => Nat.lt_of_lt_of_le (hfreshOpsAll (f, σ) (Map.find?_mem _ hfind) α hα) hm) (hnodupOps f σ hfind)⟩
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.ctxCompat]
  | case4 Γ n body α => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.ctxCompat]
    have hbody' : (Γ.addVar x (.mono (Ty.var n))).bodyFresh m := by
      constructor
      · intro y σ hfind α hmem; simp [Ctx.addVar] at hfind
        by_cases hyx : x = y
        · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind
          simp [Ty.freeVars] at hmem; subst hmem; exact .inr hm
        · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hbodyFresh.1 y σ hfind α hmem
      · intro f σ hfind α hmem; simp [Ctx.addVar] at hfind; exact hbodyFresh.2 f σ hfind α hmem
    have hih := ih
      (freshVarsAll_addVar_mono Γ x (Ty.var n) m hfreshVarsAll hfreshOpsAll).1
      (freshVarsAll_addVar_mono Γ x (Ty.var n) m hfreshVarsAll hfreshOpsAll).2
      hbody' (Nat.le_succ_of_le hm) (by
      intro y σ hfind; simp [Ctx.addVar] at hfind
      by_cases hyx : x = y
      · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind; exact List.nodup_nil
      · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hnodupVars y σ hfind) (by
      intro f σ hfind; simp [Ctx.addVar] at hfind; exact hnodupOps f σ hfind) hv₁
    rw [Subst.applyCtx_addVar] at hih
    simp [Subst.applyScheme_mono] at hih
    exact AExpr.ctxCompat_varClose_addVar (S.applyCtx Γ) x (.mono (S.apply α)) ae₁ 0 hih
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only at hv₂ hS₃
    have hn₁ := W_n_le hv₁
    have hih₁ := ih₁ hfreshVarsAll hfreshOpsAll hbodyFresh hm hnodupVars hnodupOps hv₁
    -- freshFrom for S₁
    have hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m :=
      fun x σ hf α hα => hfreshVarsAll (x, σ) (Map.find?_mem _ hf) α hα
    have hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m :=
      fun f σ hf α hα => hfreshOpsAll (f, σ) (Map.find?_mem _ hf) α hα
    have ⟨hf₁, hty₁⟩ := W_freshFrom hfreshVars hfreshOps hbodyFresh hm hv₁
    have hnc₁V := fun x σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshVars x σ h)
    have hnc₁O := fun f σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshOps f σ h)
    have hbody₂ := bodyFresh_applyCtx S₁ Γ m hbodyFresh hf₁ hnc₁V hnc₁O
    -- IH₂
    have hih₂ := ih₂ S₁ n₁
      (freshVarsAll_applyCtx S₁ Γ m hfreshVarsAll hfreshOpsAll).1
      (freshVarsAll_applyCtx S₁ Γ m hfreshVarsAll hfreshOpsAll).2
      hbody₂ (Nat.le_trans hm hn₁)
      (applyCtx_nodup_vars S₁ Γ hnodupVars)
      (applyCtx_nodup_ops S₁ Γ hnodupOps) hv₂
    -- freshFrom for S₂ and S₃
    have ⟨hf₂, hty₂⟩ := W_freshFrom
      (applyCtx_fresh_vars S₁ Γ m m (Nat.le_refl m) hfreshVars)
      (applyCtx_fresh_ops S₁ Γ m m (Nat.le_refl m) hfreshOps) hbody₂ (Nat.le_trans hm hn₁) hv₂
    have hn₂ := W_n_le hv₂
    have hunifL := apply_freeVars_ge S₂ ae₁.tyOf m hty₁ hf₂.2
    have hunifR : ∀ α ∈ (Ty.arrow ae₂.tyOf (Ty.var n₂)).freeVars, m ≤ α := by
      intro α hmem; rw [freeVars_arrow] at hmem; rw [List.mem_append] at hmem
      rcases hmem with h | h
      · exact hty₂ α h
      · simp [Ty.freeVars] at h; omega
    have hf₃ := freshFrom_unify hS₃ hunifL hunifR
    -- Rewrite context using applyCtx_compose
    have hctx : (S₃.compose (S₂.compose S₁)).applyCtx Γ = S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ)) := by
      rw [applyCtx_compose_of_noCapture S₃ (S₂.compose S₁) Γ m hfreshVarsAll hfreshOpsAll
        (freshFrom_compose S₂ S₁ m hf₁ hf₂) hf₃]
      rw [applyCtx_compose_of_noCapture S₂ S₁ Γ m hfreshVarsAll hfreshOpsAll hf₁ hf₂]
    simp [AExpr.ctxCompat]
    rw [hctx]
    -- Lift ctxCompat through S₂ and S₃
    have ⟨hncS₂V, hncS₂O⟩ := noCapture_of_applyCtx S₂ S₁ Γ m hf₂ hfreshVars hfreshOps
    have ⟨hncS₃V, hncS₃O⟩ := noCapture_of_applyCtx S₃ S₂ (S₁.applyCtx Γ) m hf₃
      (applyCtx_fresh_vars S₁ Γ m m (Nat.le_refl m) hfreshVars)
      (applyCtx_fresh_ops S₁ Γ m m (Nat.le_refl m) hfreshOps)
    constructor
    · exact AExpr.ctxCompat_applyAExpr S₃ _ _ (AExpr.ctxCompat_applyAExpr S₂ _ _ hih₁ hncS₂V hncS₂O) hncS₃V hncS₃O
    · exact AExpr.ctxCompat_applyAExpr S₃ _ _ hih₂ hncS₃V hncS₃O
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ S₂ hS₂ _ v₃ hv₃ _ v₄ hv₄
    obtain ⟨S₁, aec, n₁⟩ := v₁; obtain ⟨S₃, aet, n₂⟩ := v₃; obtain ⟨S₄, aef, n₃⟩ := v₄
    dsimp only at hv₃ hv₄ hS₂
    split at h <;> try contradiction
    rename_i S₅ hS₅; dsimp only at hS₅
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    -- freshFrom chain
    have hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m :=
      fun x σ hf α hα => hfreshVarsAll (x, σ) (Map.find?_mem _ hf) α hα
    have hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m :=
      fun f σ hf α hα => hfreshOpsAll (f, σ) (Map.find?_mem _ hf) α hα
    have ⟨hf₁, hty_c⟩ := W_freshFrom hfreshVars hfreshOps hbodyFresh hm hv₁
    have hn₁ := W_n_le hv₁
    have hf₂ : S₂.freshFrom m := freshFrom_unify hS₂ hty_c (fun α h => by simp [freeVars_bool] at h)
    have hf₂₁ := freshFrom_compose S₂ S₁ m hf₁ hf₂
    have hnc₂₁V := fun x σ h => noCapture_of_freshFrom (S₂.compose S₁) m σ.vars hf₂₁ (hfreshVars x σ h)
    have hnc₂₁O := fun f σ h => noCapture_of_freshFrom (S₂.compose S₁) m σ.vars hf₂₁ (hfreshOps f σ h)
    have hbody₂₁ := bodyFresh_applyCtx (S₂.compose S₁) Γ m hbodyFresh hf₂₁ hnc₂₁V hnc₂₁O
    have hfV₂₁ := applyCtx_fresh_vars (S₂.compose S₁) Γ m m (Nat.le_refl m) hfreshVars
    have hfO₂₁ := applyCtx_fresh_ops (S₂.compose S₁) Γ m m (Nat.le_refl m) hfreshOps
    have hndV₂₁ := applyCtx_nodup_vars (S₂.compose S₁) Γ hnodupVars
    have hndO₂₁ := applyCtx_nodup_ops (S₂.compose S₁) Γ hnodupOps
    have ⟨hf₃, hty_t⟩ := W_freshFrom hfV₂₁ hfO₂₁ hbody₂₁ (Nat.le_trans hm hn₁) hv₃
    have hn₂ := W_n_le hv₃
    have hf₃₂₁ := freshFrom_compose S₃ (S₂.compose S₁) m hf₂₁ hf₃
    have hnc₃₂₁V := fun x σ h => noCapture_of_freshFrom (S₃.compose (S₂.compose S₁)) m σ.vars hf₃₂₁ (hfreshVars x σ h)
    have hnc₃₂₁O := fun f σ h => noCapture_of_freshFrom (S₃.compose (S₂.compose S₁)) m σ.vars hf₃₂₁ (hfreshOps f σ h)
    have hbody₃₂₁ := bodyFresh_applyCtx (S₃.compose (S₂.compose S₁)) Γ m hbodyFresh hf₃₂₁ hnc₃₂₁V hnc₃₂₁O
    have hfV₃₂₁ := applyCtx_fresh_vars (S₃.compose (S₂.compose S₁)) Γ m m (Nat.le_refl m) hfreshVars
    have hfO₃₂₁ := applyCtx_fresh_ops (S₃.compose (S₂.compose S₁)) Γ m m (Nat.le_refl m) hfreshOps
    have hndV₃₂₁ := applyCtx_nodup_vars (S₃.compose (S₂.compose S₁)) Γ hnodupVars
    have hndO₃₂₁ := applyCtx_nodup_ops (S₃.compose (S₂.compose S₁)) Γ hnodupOps
    have ⟨hf₄, hty_f⟩ := W_freshFrom hfV₃₂₁ hfO₃₂₁ hbody₃₂₁ (Nat.le_trans (Nat.le_trans hm hn₁) hn₂) hv₄
    have hunifL₅ := apply_freeVars_ge S₄ aet.tyOf m hty_t hf₄.2
    have hf₅ := freshFrom_unify hS₅ hunifL₅ hty_f
    have hf₄₃₂₁ := freshFrom_compose S₄ (S₃.compose (S₂.compose S₁)) m hf₃₂₁ hf₄
    -- Context rewriting
    have hctx : (S₅.compose (S₄.compose (S₃.compose (S₂.compose S₁)))).applyCtx Γ =
        S₅.applyCtx (S₄.applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ)) := by
      rw [applyCtx_compose_of_noCapture S₅ (S₄.compose (S₃.compose (S₂.compose S₁))) Γ m hfreshVarsAll hfreshOpsAll hf₄₃₂₁ hf₅]
      rw [applyCtx_compose_of_noCapture S₄ (S₃.compose (S₂.compose S₁)) Γ m hfreshVarsAll hfreshOpsAll hf₃₂₁ hf₄]
    simp [AExpr.ctxCompat]; rw [hctx]
    -- IHs
    have hihc := ihc hfreshVarsAll hfreshOpsAll hbodyFresh hm hnodupVars hnodupOps hv₁
    have hiht := iht S₁ n₁ S₂
      (freshVarsAll_applyCtx (S₂.compose S₁) Γ m hfreshVarsAll hfreshOpsAll).1
      (freshVarsAll_applyCtx (S₂.compose S₁) Γ m hfreshVarsAll hfreshOpsAll).2
      hbody₂₁ (Nat.le_trans hm hn₁) hndV₂₁ hndO₂₁ hv₃
    have hihf := ihf S₁ S₂ S₃ n₂
      (freshVarsAll_applyCtx (S₃.compose (S₂.compose S₁)) Γ m hfreshVarsAll hfreshOpsAll).1
      (freshVarsAll_applyCtx (S₃.compose (S₂.compose S₁)) Γ m hfreshVarsAll hfreshOpsAll).2
      hbody₃₂₁ (Nat.le_trans (Nat.le_trans hm hn₁) hn₂) hndV₃₂₁ hndO₃₂₁ hv₄
    -- Lift through substitutions
    -- For S₂: need noCapture w.r.t. S₁.applyCtx Γ
    have ⟨hncS₂V, hncS₂O⟩ := noCapture_of_applyCtx S₂ S₁ Γ m hf₂ hfreshVars hfreshOps
    -- S₃ w.r.t. (S₂.compose S₁).applyCtx Γ
    have ⟨hncS₃V, hncS₃O⟩ := noCapture_of_applyCtx S₃ (S₂.compose S₁) Γ m hf₃ hfreshVars hfreshOps
    -- Need: (S₃.compose (S₂.compose S₁)).applyCtx Γ = S₃.applyCtx ((S₂.compose S₁).applyCtx Γ)
    have hctx₃₂₁ : (S₃.compose (S₂.compose S₁)).applyCtx Γ = S₃.applyCtx ((S₂.compose S₁).applyCtx Γ) :=
      applyCtx_compose_of_noCapture S₃ (S₂.compose S₁) Γ m hfreshVarsAll hfreshOpsAll hf₂₁ hf₃
    -- S₄ w.r.t. (S₃.compose (S₂.compose S₁)).applyCtx Γ
    have ⟨hncS₄V, hncS₄O⟩ := noCapture_of_applyCtx S₄ (S₃.compose (S₂.compose S₁)) Γ m hf₄ hfreshVars hfreshOps
    -- S₅ w.r.t. S₄.applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ)
    have ⟨hncS₅V, hncS₅O⟩ := noCapture_of_applyCtx S₅ S₄ ((S₃.compose (S₂.compose S₁)).applyCtx Γ) m hf₅ hfV₃₂₁ hfO₃₂₁
    -- Condition: lift ihc through S₂, S₃, S₄, S₅
    have hc₂ := AExpr.ctxCompat_applyAExpr S₂ _ _ hihc hncS₂V hncS₂O
    -- Rewrite context: S₂.applyCtx (S₁.applyCtx Γ) = (S₂.compose S₁).applyCtx Γ
    have hctx₂₁ : (S₂.compose S₁).applyCtx Γ = S₂.applyCtx (S₁.applyCtx Γ) :=
      applyCtx_compose_of_noCapture S₂ S₁ Γ m hfreshVarsAll hfreshOpsAll hf₁ hf₂
    -- Work with composed contexts to avoid rewrite tangles
    -- Condition: lift ihc through S₂ (in decomposed form), then S₃ (using hctx₂₁), then S₄, S₅
    have hc₂ := AExpr.ctxCompat_applyAExpr S₂ _ _ hihc hncS₂V hncS₂O
    rw [hctx₂₁] at hncS₃V hncS₃O
    have hc₃ := AExpr.ctxCompat_applyAExpr S₃ _ _ hc₂ hncS₃V hncS₃O
    -- hc₃ is in S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ)), rewrite to composed
    rw [← hctx₂₁] at hc₃; rw [← hctx₃₂₁] at hc₃
    -- Now hc₃ is in (S₃.compose (S₂.compose S₁)).applyCtx Γ
    have hc₄ := AExpr.ctxCompat_applyAExpr S₄ _ _ hc₃ hncS₄V hncS₄O
    have hc₅ := AExpr.ctxCompat_applyAExpr S₅ _ _ hc₄ hncS₅V hncS₅O
    -- Then: lift hiht through S₄, S₅
    rw [hctx₃₂₁] at hncS₄V hncS₄O
    have ht₄ := AExpr.ctxCompat_applyAExpr S₄ _ _ hiht hncS₄V hncS₄O
    rw [← hctx₃₂₁] at ht₄
    have ht₅ := AExpr.ctxCompat_applyAExpr S₅ _ _ ht₄ hncS₅V hncS₅O
    -- Else: lift hihf through S₅
    have hf₅' := AExpr.ctxCompat_applyAExpr S₅ _ _ hihf hncS₅V hncS₅O
    exact ⟨hc₅, ht₅, hf₅'⟩
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    dsimp only at hv₂ hS₃
    have hn₁ := W_n_le hv₁
    have hih₁ := ih₁ hfreshVarsAll hfreshOpsAll hbodyFresh hm hnodupVars hnodupOps hv₁
    have hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < m :=
      fun x σ hf α hα => hfreshVarsAll (x, σ) (Map.find?_mem _ hf) α hα
    have hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < m :=
      fun f σ hf α hα => hfreshOpsAll (f, σ) (Map.find?_mem _ hf) α hα
    have ⟨hf₁, hty₁⟩ := W_freshFrom hfreshVars hfreshOps hbodyFresh hm hv₁
    have hnc₁V := fun x σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshVars x σ h)
    have hnc₁O := fun f σ h => noCapture_of_freshFrom S₁ m σ.vars hf₁ (hfreshOps f σ h)
    have hbody₂ := bodyFresh_applyCtx S₁ Γ m hbodyFresh hf₁ hnc₁V hnc₁O
    have hfV₁ := applyCtx_fresh_vars S₁ Γ m m (Nat.le_refl m) hfreshVars
    have hfO₁ := applyCtx_fresh_ops S₁ Γ m m (Nat.le_refl m) hfreshOps
    have hih₂ := ih₂ S₁ n₁
      (freshVarsAll_applyCtx S₁ Γ m hfreshVarsAll hfreshOpsAll).1
      (freshVarsAll_applyCtx S₁ Γ m hfreshVarsAll hfreshOpsAll).2
      hbody₂ (Nat.le_trans hm hn₁)
      (applyCtx_nodup_vars S₁ Γ hnodupVars) (applyCtx_nodup_ops S₁ Γ hnodupOps) hv₂
    have ⟨hf₂, hty₂⟩ := W_freshFrom hfV₁ hfO₁ hbody₂ (Nat.le_trans hm hn₁) hv₂
    have hunifL := apply_freeVars_ge S₂ ae₁.tyOf m hty₁ hf₂.2
    have hf₃ := freshFrom_unify hS₃ hunifL hty₂
    have hctx : (S₃.compose (S₂.compose S₁)).applyCtx Γ = S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ)) := by
      rw [applyCtx_compose_of_noCapture S₃ (S₂.compose S₁) Γ m hfreshVarsAll hfreshOpsAll
        (freshFrom_compose S₂ S₁ m hf₁ hf₂) hf₃]
      rw [applyCtx_compose_of_noCapture S₂ S₁ Γ m hfreshVarsAll hfreshOpsAll hf₁ hf₂]
    simp [AExpr.ctxCompat]; rw [hctx]
    have ⟨hncS₂V, hncS₂O⟩ := noCapture_of_applyCtx S₂ S₁ Γ m hf₂ hfreshVars hfreshOps
    have ⟨hncS₃V, hncS₃O⟩ := noCapture_of_applyCtx S₃ S₂ (S₁.applyCtx Γ) m hf₃ hfV₁ hfO₁
    constructor
    · exact AExpr.ctxCompat_applyAExpr S₃ _ _ (AExpr.ctxCompat_applyAExpr S₂ _ _ hih₁ hncS₂V hncS₂O) hncS₃V hncS₃O
    · exact AExpr.ctxCompat_applyAExpr S₃ _ _ hih₂ hncS₃V hncS₃O
  | case8 Γ n k body => -- quant
    rename_i α x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ S₂ hS₂
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; dsimp only at hS₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.ctxCompat]
    -- Same extended context setup as case4
    have hfreshVarsAll' := (freshVarsAll_addVar_mono Γ x α m hfreshVarsAll hfreshOpsAll).1
    have hfreshOpsAll' := (freshVarsAll_addVar_mono Γ x α m hfreshVarsAll hfreshOpsAll).2
    have hfreshVars' : ∀ y σ, (Γ.addVar x (.mono α)).vars.find? y = some σ → ∀ β ∈ σ.vars, β < m :=
      fun y σ hf β hβ => hfreshVarsAll' (y, σ) (Map.find?_mem _ hf) β hβ
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono α)).ops.find? f = some σ → ∀ β ∈ σ.vars, β < m :=
      fun f σ hf β hβ => hfreshOpsAll' (f, σ) (Map.find?_mem _ hf) β hβ
    have hbody' : (Γ.addVar x (.mono α)).bodyFresh m := by
      constructor
      · intro y σ hfind β hmem; simp [Ctx.addVar] at hfind
        by_cases hyx : x = y
        · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind
          show β ∈ ([] : List Nat) ∨ m ≤ β
          simp only [List.not_mem_nil, false_or]
          have : β ∈ (Ty.var n).freeVars := hmem
          simp [Ty.freeVars] at this; subst this; exact hm
        · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hbodyFresh.1 y σ hfind β hmem
      · intro f σ hfind β hmem; simp [Ctx.addVar] at hfind; exact hbodyFresh.2 f σ hfind β hmem
    have hih₁ := ih
      hfreshVarsAll' hfreshOpsAll'
      hbody' (Nat.le_succ_of_le hm) (by
      intro y σ hfind; simp [Ctx.addVar] at hfind
      by_cases hyx : x = y
      · subst hyx; rw [Map.find?_insert_self] at hfind; simp [Scheme.mono] at hfind; subst hfind; exact List.nodup_nil
      · rw [Map.find?_insert_ne _ _ _ _ hyx] at hfind; exact hnodupVars y σ hfind) (by
      intro f σ hfind; simp [Ctx.addVar] at hfind; exact hnodupOps f σ hfind) hv₁
    -- freshFrom for S₁ and S₂
    have ⟨hf₁, hty₁⟩ := W_freshFrom hfreshVars' hfreshOps' hbody' (Nat.le_succ_of_le hm) hv₁
    have hf₂ : S₂.freshFrom m := freshFrom_unify hS₂ hty₁ (fun β h => by simp [freeVars_bool] at h)
    -- Lift ae₁ through S₂
    have ⟨hncS₂V, hncS₂O⟩ := noCapture_of_applyCtx S₂ S₁ (Γ.addVar x (.mono α)) m hf₂ hfreshVars' hfreshOps'
    have hih₂ := AExpr.ctxCompat_applyAExpr S₂ _ _ hih₁ hncS₂V hncS₂O
    -- Rewrite contexts using applyCtx_addVar
    rw [Subst.applyCtx_addVar] at hih₂; simp [Subst.applyScheme_mono] at hih₂
    rw [Subst.applyCtx_addVar] at hih₂; simp [Subst.applyScheme_mono] at hih₂
    -- hih₂ : (S₂.applyAExpr ae₁).ctxCompat ((S₂.applyCtx (S₁.applyCtx Γ)).addVar x (.mono (S₂.apply (S₁.apply α))))
    -- Use varClose_addVar
    have hvc := AExpr.ctxCompat_varClose_addVar (S₂.applyCtx (S₁.applyCtx Γ)) x _ _ 0 hih₂
    -- Rewrite (S₂.compose S₁).applyCtx Γ = S₂.applyCtx (S₁.applyCtx Γ)
    have hctxΓ : (S₂.compose S₁).applyCtx Γ = S₂.applyCtx (S₁.applyCtx Γ) :=
      applyCtx_compose_of_noCapture S₂ S₁ Γ m hfreshVarsAll hfreshOpsAll hf₁ hf₂
    rw [hctxΓ]; exact hvc
  | case9 => contradiction

---------------------------------------------------------------------
-- Erasure: W produces an annotated expression that erases to the input
---------------------------------------------------------------------

theorem W_erase (h : W Γ e n = .ok (S, ae, n')) :
    ae.erase = e := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | case4 Γ n body α => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.erase, AExpr.erase_varClose, ih hv₁]
    exact Expr.varClose_varOpen _ _ _ (freshFor_fresh body)
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.erase, AExpr.erase_applyAExpr, ih₁ hv₁, ih₂ _ _ hv₂]
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.erase, AExpr.erase_applyAExpr, ihc hvc, iht _ _ _ hvt, ihf _ _ _ _ hvf]
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.erase, AExpr.erase_applyAExpr, ih₁ hv₁, ih₂ _ _ hv₂]
  | case8 Γ n k body => -- quant
    rename_i ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ S₂ hS₂; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [AExpr.erase, AExpr.erase_applyAExpr, AExpr.erase_varClose, ih hv₁]
    exact Expr.varClose_varOpen _ _ _ (freshFor_fresh body)
  | case9 => contradiction

---------------------------------------------------------------------
-- Alternative soundness: composing W_well_typed, W_ctxCompat,
-- and HasTypeA_implies_HasType
---------------------------------------------------------------------

/-
Theorem: If `W Γ e n = .ok (S, ae, n')`, then
  `ae.erase = e ∧ HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf)`.

Proof:
  1. `W_well_typed h` gives `HasTypeA [] ae ae.tyOf`.
  2. `W_ctxCompat h` gives `ae.ctxCompat (S.applyCtx Γ)`.
  3. `HasTypeA_implies_HasType ae ae.tyOf (S.applyCtx Γ)` applied to 1 and 2
     gives `HasType (S.applyCtx Γ) ae.erase (Scheme.mono ae.tyOf)`.
  4. `W_erase h` gives `ae.erase = e`.
  5. Rewrite 4 in 3 to conclude.
-/

theorem W_sound_aux
  (hfreshVarsAll : ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < n)
  (hfreshOpsAll : ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < n)
  (hbodyFresh : Γ.bodyFresh n)
  (hnodupVars : ∀ x σ, Γ.vars.find? x = some σ → σ.vars.Nodup)
  (hnodupOps : ∀ f σ, Γ.ops.find? f = some σ → σ.vars.Nodup)
  (h : W Γ e n = .ok (S, ae, n')):
    ae.erase = e ∧ HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf) := by
  have herase := W_erase h
  have htyA   := W_well_typed h
  have hcompat := W_ctxCompat hfreshVarsAll hfreshOpsAll hbodyFresh (Nat.le_refl n) hnodupVars hnodupOps h
  have hty    := HasTypeA_implies_HasType ae ae.tyOf (S.applyCtx Γ) htyA hcompat
  exact ⟨herase, herase ▸ hty⟩

---------------------------------------------------------------------
-- Wrapper: compute fresh counter from context, removing preconditions
---------------------------------------------------------------------

/-- Largest bound type-variable index occurring in a scheme's quantifier list. -/
def Scheme.maxBoundVar (σ : Scheme) : Nat :=
  σ.vars.foldl max 0

/-- Largest bound type-variable index across all schemes in a context. -/
def Ctx.maxBoundVar (Γ : Ctx) : Nat :=
  let mv := Γ.vars.values.foldl (fun acc σ => max acc σ.maxBoundVar) 0
  let mo := Γ.ops.values.foldl (fun acc σ => max acc σ.maxBoundVar) 0
  max mv mo

private theorem List.foldl_max_ge_of_init (l: List α) (init : Nat) (f: α -> Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
    induction l generalizing init <;> grind

private theorem List.foldl_max_ge_of_mem {l : List α} {a : α} (h : a ∈ l) (init : Nat) (f: α -> Nat) :
    f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => grind
  | cons x xs ih =>
    simp only [List.foldl]
    simp at h; cases h
    . subst_vars
      have := foldl_max_ge_of_init xs (max init (f x)) f
      grind
    . grind

private theorem Scheme.maxBoundVar_ge_of_mem {σ : Scheme} {α : Nat} (h : α ∈ σ.vars) :
    α ≤ σ.maxBoundVar := by
  exact List.foldl_max_ge_of_mem h 0 (fun x => x)

private theorem List.foldl_max_schemes_ge {l : List Scheme} {σ : Scheme} (hmem : σ ∈ l) (init : Nat) :
    σ.maxBoundVar ≤ l.foldl (fun acc s => max acc s.maxBoundVar) init := by
  apply foldl_max_ge_of_mem; assumption

private theorem Map.mem_values_of_mem {m : Map α β} {p : α × β} (h : List.Mem p m) :
    p.2 ∈ Map.values m := by
  induction m with
  | nil => cases h
  | cons hd tl ih =>
    simp [Map.values]; cases h with
    | head => left; rfl
    | tail _ hmem => right; exact ih hmem

private theorem Ctx.maxBoundVar_freshAll_vars (Γ : Ctx) :
    ∀ (p : String × Scheme), List.Mem p Γ.vars → ∀ α ∈ p.2.vars, α < Γ.maxBoundVar + 1 := by
  intro p hmem α hα
  have hval := Map.mem_values_of_mem hmem
  have h1 := List.foldl_max_schemes_ge hval 0
  have h2 := Scheme.maxBoundVar_ge_of_mem hα
  have h3 : Γ.vars.values.foldl (fun acc s => max acc s.maxBoundVar) 0 ≤ Γ.maxBoundVar :=
    Nat.le_max_left _ _
  omega

private theorem Ctx.maxBoundVar_freshAll_ops (Γ : Ctx) :
    ∀ (p : String × Scheme), List.Mem p Γ.ops → ∀ α ∈ p.2.vars, α < Γ.maxBoundVar + 1 := by
  intro p hmem α hα
  have hval := Map.mem_values_of_mem hmem
  have h1 := List.foldl_max_schemes_ge hval 0
  have h2 := Scheme.maxBoundVar_ge_of_mem hα
  have h3 : Γ.ops.values.foldl (fun acc s => max acc s.maxBoundVar) 0 ≤ Γ.maxBoundVar :=
    Nat.le_max_right _ _
  omega

/-- Algorithm W with automatic fresh-counter computation. -/
def W_infer (Γ : Ctx) (e : Expr) : Except String (Subst × AExpr × Nat) :=
  W Γ e (Γ.maxBoundVar + 1)

/-- Soundness of `W_infer` — requires Nodup for context schemes. -/
theorem W_sound
  (hnodupVars : ∀ x σ, Γ.vars.find? x = some σ → σ.vars.Nodup)
  (hnodupOps : ∀ f σ, Γ.ops.find? f = some σ → σ.vars.Nodup)
  (hbodyFresh : Γ.bodyFresh (Γ.maxBoundVar + 1))
  (h : W_infer Γ e = .ok (S, ae, n')):
    ae.erase = e ∧ HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf) :=
  W_sound_aux
    (Ctx.maxBoundVar_freshAll_vars Γ) (Ctx.maxBoundVar_freshAll_ops Γ)
    hbodyFresh hnodupVars hnodupOps h

end HM
