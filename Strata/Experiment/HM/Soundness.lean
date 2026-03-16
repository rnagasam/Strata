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
-- Helpers for instantiate_isInstanceOf
---------------------------------------------------------------------

private theorem Subst.apply_nil (t : Ty) : Subst.apply [] t = t := by
  induction t using Ty.ind' with
  | hvar n => simp [Subst.apply, Map.find?]
  | hcon name args ih =>
    simp only [Subst.apply, List.attach_map_val]; congr 1
    induction args with
    | nil => simp
    | cons a as ihas =>
      simp only [List.map_cons]; congr 1
      · exact ih a (List.mem_cons_self ..)
      · exact ihas (fun t ht => ih t (List.mem_cons_of_mem _ ht))

private theorem Subst.apply_cons_fresh (α : Nat) (τ : Ty) (S : Subst) (t : Ty)
    (hfresh : Subst.apply S τ = τ) :
    Subst.apply ((α, τ) :: S) t = Subst.apply S (t.substVar α τ) := by
  induction t using Ty.ind' with
  | hvar m =>
    simp only [Subst.apply, Ty.substVar, Map.find?]
    by_cases h : m = α
    · subst h; simp [hfresh]
    · simp [h, Ne.symm h, Subst.apply]
  | hcon name args ih =>
    simp only [Subst.apply, Ty.substVar, List.attach_map_val]; congr 1
    induction args <;> simp_all

private theorem Map.find?_none_of_forall {S : List (Nat × β)} {m : Nat}
    (h : ∀ k v, (k, v) ∈ S → k ≠ m) : Map.find? S m = none := by
  induction S with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [Map.find?]
    have hp := h k v (List.mem_cons_self ..)
    simp [hp]
    exact ih (fun k' v' hk' => h k' v' (List.mem_cons_of_mem _ hk'))

private theorem mapIdx_key_mem {rest : List Nat} {g : Nat → Nat → Ty}
    {k : Nat} {v : Ty} (h : (k, v) ∈ rest.mapIdx (fun i α => (α, g i α))) :
    k ∈ rest := by
  induction rest generalizing g with
  | nil => simp [List.mapIdx_nil] at h
  | cons β rest' ih =>
    rw [List.mapIdx_cons] at h
    cases h with
    | head => simp
    | tail _ h => exact List.mem_cons_of_mem _ (ih h)

private theorem Ty.substVar_notin (α : Nat) (τ body : Ty)
    (h : α ∉ body.freeVars) : body.substVar α τ = body := by
  induction body using Ty.ind' with
  | hvar m => simp [Ty.freeVars] at h; unfold Ty.substVar; simp [Ne.symm h]
  | hcon name args ih =>
    simp only [Ty.substVar, Ty.con.injEq, true_and]
    have : ∀ t ∈ args, α ∉ t.freeVars := fun t ht habs =>
      h (by unfold Ty.freeVars; exact List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, habs⟩)
    induction args <;> simp_all

private theorem Ty.substVar_freeVars_notin (α β : Nat) (τ body : Ty)
    (hbody : α ∉ body.freeVars) (hτ : α ∉ τ.freeVars) :
    α ∉ (body.substVar β τ).freeVars := by
  induction body using Ty.ind' with
  | hvar m => unfold Ty.substVar; split; exact hτ; simpa [Ty.freeVars] using hbody
  | hcon name args ih =>
    unfold Ty.substVar; show α ∉ (Ty.con name (args.attach.map fun ⟨t, _⟩ => t.substVar β τ)).freeVars
    unfold Ty.freeVars; intro habs; rw [List.mem_flatMap] at habs
    obtain ⟨⟨t', ht'⟩, _, hmem'⟩ := habs
    have ht'in : t' ∈ (args.attach.map fun ⟨t, _⟩ => t.substVar β τ) := ht'
    rw [List.mem_map] at ht'in; obtain ⟨⟨a, ha⟩, _, rfl⟩ := ht'in
    exact ih a ha (fun h => hbody (by unfold Ty.freeVars; exact List.mem_flatMap.mpr ⟨⟨a, ha⟩, List.mem_attach _ _, h⟩)) hmem'

private theorem Ty.substVar_removes_var (α : Nat) (τ body : Ty)
    (hτ : α ∉ τ.freeVars) :
    α ∉ (body.substVar α τ).freeVars := by
  induction body using Ty.ind' with
  | hvar m =>
    unfold Ty.substVar
    by_cases h : m = α
    · simp [h, hτ]
    · simp [h, Ty.freeVars]; exact Ne.symm h
  | hcon name args ih =>
    unfold Ty.substVar; show α ∉ (Ty.con name (args.attach.map fun ⟨t, _⟩ => t.substVar α τ)).freeVars
    unfold Ty.freeVars; intro habs; rw [List.mem_flatMap] at habs
    obtain ⟨⟨t', ht'⟩, _, hmem'⟩ := habs
    have ht'in : t' ∈ (args.attach.map fun ⟨t, _⟩ => t.substVar α τ) := ht'
    rw [List.mem_map] at ht'in; obtain ⟨⟨a, ha⟩, _, rfl⟩ := ht'in
    exact ih a ha hmem'

private theorem openAll_removeAll_eq
    (S : List (Nat × Ty)) (vars : List Nat) (body : Ty) (α : Nat)
    (hbody : α ∉ body.freeVars)
    (hvals : ∀ k τ, (k, τ) ∈ S → α ∉ τ.freeVars)
    (hcover : α ∉ vars ∨ ∃ p ∈ S, p.1 = α) :
    Scheme.openAll S ⟨vars.removeAll [α], body⟩ =
    Scheme.openAll S ⟨vars, body⟩ := by
  induction S generalizing vars body with
  | nil =>
    cases hcover with
    | inl h => congr 1; simp [List.removeAll]; intro x hx heq; exact absurd (heq ▸ hx) h
    | inr h => obtain ⟨_, hp, _⟩ := h; simp at hp
  | cons p S' ihS =>
    obtain ⟨β, τ⟩ := p
    simp only [Scheme.openAll, List.foldl_cons]
    by_cases hβα : β = α
    · have hα_notin_rem : α ∉ vars.removeAll [α] := by simp [List.removeAll]
      rw [show Scheme.open β τ ⟨vars.removeAll [α], body⟩ = ⟨vars.removeAll [α], body⟩ from by
        rw [hβα]; simp [Scheme.open, hα_notin_rem]]
      by_cases hαv : α ∈ vars
      · rw [show Scheme.open β τ ⟨vars, body⟩ = ⟨vars.removeAll [α], body.substVar α τ⟩ from by
          rw [hβα]; simp [Scheme.open, hαv]]
        rw [Ty.substVar_notin α τ body hbody]
      · rw [show Scheme.open β τ ⟨vars, body⟩ = ⟨vars, body⟩ from by
          rw [hβα]; simp [Scheme.open, hαv]]
        exact ihS vars body hbody (fun k τ' hk => hvals k τ' (.tail _ hk)) (.inl hαv)
    · by_cases hβv : β ∈ vars
      · have hβrem : β ∈ vars.removeAll [α] := by
          simp [List.removeAll]; exact ⟨hβv, fun h => hβα h⟩
        rw [show Scheme.open β τ ⟨vars.removeAll [α], body⟩ =
            ⟨(vars.removeAll [α]).removeAll [β], body.substVar β τ⟩ from by simp [Scheme.open, hβrem]]
        rw [show Scheme.open β τ ⟨vars, body⟩ =
            ⟨vars.removeAll [β], body.substVar β τ⟩ from by simp [Scheme.open, hβv]]
        rw [show (vars.removeAll [α]).removeAll [β] = (vars.removeAll [β]).removeAll [α] from by
          simp [List.removeAll, List.filter_filter]; congr 1; ext x; simp [Bool.and_comm]]
        exact ihS (vars.removeAll [β]) (body.substVar β τ)
          (Ty.substVar_freeVars_notin α β τ body hbody (hvals β τ (.head ..)))
          (fun k τ' hk => hvals k τ' (.tail _ hk))
          (by cases hcover with
              | inl h => left; simp [List.removeAll]; exact fun h' => absurd h' h
              | inr h =>
                obtain ⟨⟨k, v⟩, hkv, hkeq⟩ := h
                cases hkv with
                | head => simp at hkeq; exact absurd hkeq hβα
                | tail _ h => right; exact ⟨⟨k, v⟩, h, hkeq⟩)
      · have hβrem : β ∉ vars.removeAll [α] := by
          simp [List.removeAll]; intro h; exact absurd h hβv
        rw [show Scheme.open β τ ⟨vars.removeAll [α], body⟩ = ⟨vars.removeAll [α], body⟩ from by
          simp [Scheme.open, hβrem]]
        rw [show Scheme.open β τ ⟨vars, body⟩ = ⟨vars, body⟩ from by simp [Scheme.open, hβv]]
        exact ihS vars body hbody (fun k τ' hk => hvals k τ' (.tail _ hk))
          (by cases hcover with
              | inl h => left; exact h
              | inr h =>
                obtain ⟨⟨k, v⟩, hkv, hkeq⟩ := h
                cases hkv with
                | head => simp at hkeq; exact absurd hkeq hβα
                | tail _ h => right; exact ⟨⟨k, v⟩, h, hkeq⟩)

private theorem mapIdx_val_shape {l : List Nat} {k : Nat} {τ : Ty} {m : Nat}
    (h : (k, τ) ∈ l.mapIdx (fun i v => (v, Ty.var (m + i)))) :
    ∃ j, τ = Ty.var (m + j) := by
  induction l generalizing k m with
  | nil => simp [List.mapIdx_nil] at h
  | cons β rest' ih =>
    rw [List.mapIdx_cons] at h
    cases h with
    | head => exact ⟨0, by simp⟩
    | tail _ h =>
      have heq : (fun (i : Nat) (v : Nat) => (v, Ty.var (m + (i + 1)))) =
                 (fun (i : Nat) (v : Nat) => (v, Ty.var ((m + 1) + i))) := by
        funext i v; show (v, Ty.var (m + (i + 1))) = (v, Ty.var ((m + 1) + i)); congr 1; congr 1; omega
      rw [heq] at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j + 1, by rw [hj]; congr 1; omega⟩

private theorem mapIdx_mem_of_mem {l : List Nat} {α : Nat} {m : Nat}
    (h : α ∈ l) :
    ∃ p ∈ l.mapIdx (fun i (v : Nat) => (v, Ty.var (m + i))), p.1 = α := by
  induction l generalizing m with
  | nil => simp at h
  | cons β rest' ih =>
    cases h with
    | head => exact ⟨(α, Ty.var (m + 0)), by rw [List.mapIdx_cons]; exact .head .., rfl⟩
    | tail _ h =>
      obtain ⟨p, hp, hpeq⟩ := ih (m := m + 1) h
      have heq : (fun (i : Nat) (v : Nat) => (v, Ty.var ((m + 1) + i))) =
                 (fun (i : Nat) (v : Nat) => (v, Ty.var (m + (i + 1)))) := by
        funext i v; show (v, Ty.var ((m + 1) + i)) = (v, Ty.var (m + (i + 1))); congr 1; congr 1; omega
      rw [heq] at hp
      exact ⟨p, by rw [List.mapIdx_cons]; exact .tail _ hp, hpeq⟩

---------------------------------------------------------------------
-- Helper: openAll with mapIdx substitution equals mono of Subst.apply
---------------------------------------------------------------------

private theorem openAll_mapIdx_eq (vars : List Nat) (body : Ty) (n : Nat)
    (hfresh : ∀ v ∈ vars, v < n) :
    Scheme.openAll (vars.mapIdx (fun i α => (α, Ty.var (n + i))))
      ⟨vars, body⟩ =
    Scheme.mono (Subst.apply (vars.mapIdx (fun i α => (α, Ty.var (n + i)))) body) := by
  induction vars generalizing body n with
  | nil =>
    simp only [List.mapIdx_nil, Scheme.openAll, List.foldl_nil, Scheme.mono]
    exact congrArg (Scheme.mk []) (Subst.apply_nil body).symm
  | cons α rest ih =>
    have hα : α < n := hfresh α (List.mem_cons_self ..)
    have hrest : ∀ v ∈ rest, v < n := fun v hv => hfresh v (List.mem_cons_of_mem _ hv)
    simp only [List.mapIdx_cons]
    show Scheme.openAll (rest.mapIdx (fun i v => (v, Ty.var (n + (i + 1)))))
        (Scheme.open α (Ty.var (n + 0)) ⟨α :: rest, body⟩) =
      Scheme.mono (Subst.apply ((α, Ty.var (n + 0)) :: rest.mapIdx (fun i v => (v, Ty.var (n + (i + 1))))) body)
    rw [show Scheme.open α (Ty.var (n + 0)) ⟨α :: rest, body⟩ =
        ⟨(α :: rest).removeAll [α], body.substVar α (Ty.var n)⟩ from by simp [Scheme.open]]
    simp only [Nat.add_zero]
    have happly_n : Subst.apply (rest.mapIdx (fun i v => (v, Ty.var (n + (i + 1))))) (Ty.var n) = Ty.var n := by
      simp only [Subst.apply]
      have : Map.find? (rest.mapIdx (fun i v => (v, Ty.var (n + (i + 1))))) n = none := by
        apply Map.find?_none_of_forall
        intro k v hkv; exact Nat.ne_of_lt (hrest k (mapIdx_key_mem hkv))
      simp [this]
    rw [Subst.apply_cons_fresh α (Ty.var n) _ body happly_n]
    rw [show (α :: rest).removeAll [α] = rest.removeAll [α] from by simp [List.removeAll]]
    have hα_notin_body : α ∉ (body.substVar α (Ty.var n)).freeVars :=
      Ty.substVar_removes_var α (Ty.var n) body (by simp [Ty.freeVars]; omega)
    -- Rewrite function to canonical form n+1+i
    have hfn : (fun (i : Nat) (v : Nat) => (v, Ty.var (n + (i + 1)))) =
               (fun (i : Nat) (v : Nat) => (v, Ty.var ((n + 1) + i))) := by
      funext i v; show (v, Ty.var (n + (i + 1))) = (v, Ty.var (n + 1 + i)); congr 1; congr 1; omega
    rw [hfn]
    have hα_notin_vals : ∀ k τ, (k, τ) ∈ rest.mapIdx (fun i v => (v, Ty.var ((n + 1) + i))) → α ∉ τ.freeVars := by
      intro k τ hkτ
      obtain ⟨j, rfl⟩ := mapIdx_val_shape hkτ
      simp [Ty.freeVars]; omega
    have hcover : α ∉ rest ∨ ∃ p ∈ rest.mapIdx (fun i v => (v, Ty.var ((n + 1) + i))), p.1 = α := by
      by_cases hα_rest : α ∈ rest
      · right; exact mapIdx_mem_of_mem hα_rest
      · left; exact hα_rest
    rw [openAll_removeAll_eq _ rest _ α hα_notin_body hα_notin_vals hcover]
    exact ih (body.substVar α (Ty.var n)) (n + 1) (fun v hv => Nat.lt_succ_of_lt (hrest v hv))

---------------------------------------------------------------------
-- Helper: instantiating a scheme produces an instance
---------------------------------------------------------------------

theorem Scheme.instantiate_isInstanceOf (σ : Scheme) (n : Nat)
    (hfresh : ∀ α ∈ σ.vars, α < n) :
    σ.isInstanceOf (σ.instantiate n).1 := by
  simp only [Scheme.isInstanceOf, Scheme.instantiate]
  exact ⟨σ.vars.mapIdx (fun i α => (α, Ty.var (n + i))),
         openAll_mapIdx_eq σ.vars σ.body n hfresh⟩

---------------------------------------------------------------------
-- Helper: isInstanceOf lifts through substitution under freshness
---------------------------------------------------------------------

private theorem Map.find?_some_mem_values {S : Map α β} [DecidableEq α] {k : α} {v : β}
    (h : S.find? k = some v) : v ∈ S.values := by
  induction S with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    simp [Map.find?] at h
    split at h
    · cases h; simp [Map.values]
    · simp [Map.values]; right; exact ih h

private theorem substFreeVars_mem {S : Subst} {v : Ty} {α : Nat}
    (hv : v ∈ S.values) (hα : α ∈ v.freeVars) : α ∈ substFreeVars S :=
  List.mem_flatMap.mpr ⟨v, hv, hα⟩

private theorem Subst.apply_substVar_comm (S : Subst) (α : Nat) (τ body : Ty)
    (hdom : S.find? α = none)
    (hrange : α ∉ substFreeVars S) :
    S.apply (body.substVar α τ) = (S.apply body).substVar α (S.apply τ) := by
  induction body using Ty.ind' with
  | hvar m =>
    simp only [Ty.substVar]
    by_cases h : m = α
    · subst h; simp [Ty.substVar, Subst.apply, hdom]
    · simp [h]
      -- LHS: S.apply (Ty.var m), RHS: (S.apply (Ty.var m)).substVar α (S.apply τ)
      -- Need: (S.apply (Ty.var m)).substVar α (S.apply τ) = S.apply (Ty.var m)
      suffices hsuff : α ∉ (S.apply (Ty.var m)).freeVars by
        rw [Ty.substVar_notin α (S.apply τ) (S.apply (Ty.var m)) hsuff]
      simp only [Subst.apply]
      cases hf : S.find? m with
      | none => simp [Ty.freeVars]; exact Ne.symm h
      | some t =>
        exact fun hmem => hrange (substFreeVars_mem (Map.find?_some_mem_values hf) hmem)
  | hcon name args ih =>
    simp only [Ty.substVar, Subst.apply, List.attach_map_val]
    congr 1
    induction args <;> simp_all

private theorem filter_find?_none_of_mem {S : Subst} {α : Nat} {vars : List Nat}
    (h : α ∈ vars) : Map.find? (S.filter (fun p => decide (p.1 ∉ vars))) α = none := by
  induction S with
  | nil => simp [Map.find?]
  | cons p rest ih =>
    simp only [List.filter_cons]
    split
    · rename_i hfilt
      simp only [Map.find?]
      split
      · rename_i heq; subst heq
        simp only [decide_eq_true_eq] at hfilt; exact absurd h hfilt
      · exact ih
    · exact ih

private theorem Map.values_filter_subset {S : List (α × β)} {p : α × β → Bool} {v : β}
    (h : v ∈ Map.values (S.filter p)) : v ∈ Map.values S := by
  induction S with
  | nil => simp [Map.values] at h
  | cons q rest ih =>
    simp only [List.filter_cons] at h
    split at h
    · simp [Map.values] at h ⊢; cases h with
      | inl h => left; exact h
      | inr h => right; exact ih h
    · simp [Map.values]; right; exact ih h

private theorem filter_substFreeVars_subset {S : Subst} {p : Nat × Ty → Bool} {α : Nat}
    (h : α ∉ substFreeVars S) : α ∉ substFreeVars (S.filter p) := by
  intro habs; apply h
  simp only [substFreeVars] at *
  rw [List.mem_flatMap] at habs ⊢
  obtain ⟨v, hv, hα⟩ := habs
  exact ⟨v, Map.values_filter_subset hv, hα⟩

private theorem filter_find?_eq_of_notin {S : Subst} {vars : List Nat} {m : Nat}
    (hm : m ∉ vars) : Map.find? (S.filter (fun p => decide (p.1 ∉ vars))) m = Map.find? S m := by
  induction S with
  | nil => simp [Map.find?]
  | cons q rest ih =>
    obtain ⟨k, v⟩ := q
    simp only [List.filter_cons, decide_eq_true_eq]
    split
    · rename_i hk
      simp only [Map.find?]
      split
      · rfl
      · exact ih
    · rename_i hk
      have hk' : k ∈ vars := by simpa using hk
      have hkm : ¬(k = m) := fun h => hm (h ▸ hk')
      simp only [Map.find?, hkm, ite_false]
      exact ih

private theorem Subst.apply_filter_eq {S : Subst} {vars : List Nat} (τ : Ty)
    (h : ∀ v ∈ vars, v ∉ τ.freeVars) :
    Subst.apply (S.filter (fun p => decide (p.1 ∉ vars))) τ = S.apply τ := by
  induction τ using Ty.ind' with
  | hvar m =>
    by_cases hm : m ∈ vars
    · exact absurd (by simp [Ty.freeVars]) (h m hm)
    · simp only [Subst.apply, filter_find?_eq_of_notin hm]
  | hcon name args ih =>
    simp only [Subst.apply, List.attach_map_val]; congr 1
    induction args with
    | nil => simp
    | cons a as ihas =>
      have ha : ∀ v ∈ vars, v ∉ a.freeVars := fun v hv habs =>
        h v hv (by unfold Ty.freeVars; exact List.mem_flatMap.mpr ⟨⟨a, List.mem_cons_self ..⟩, List.mem_attach _ _, habs⟩)
      have has : ∀ v ∈ vars, v ∉ (Ty.con name as).freeVars := by
        intro v hv habs
        apply h v hv
        unfold Ty.freeVars at habs ⊢
        exact List.mem_flatMap.mpr (by
          obtain ⟨⟨t, ht⟩, _, hmem⟩ := List.mem_flatMap.mp habs
          exact ⟨⟨t, List.mem_cons_of_mem _ ht⟩, List.mem_attach _ _, hmem⟩)
      simp only [List.map_cons]; congr 1
      · exact ih a (List.mem_cons_self ..) ha
      · exact ihas (fun t ht ht2 => ih t (List.mem_cons_of_mem _ ht) ht2) has

private theorem openAll_apply_comm (S' : Subst) (w : List (Nat × Ty)) (vars : List Nat) (body : Ty)
    (hdom : ∀ α ∈ vars, Map.find? S' α = none)
    (hrange : ∀ α ∈ vars, α ∉ substFreeVars S') :
    Scheme.openAll (w.map (fun p => (p.1, S'.apply p.2))) ⟨vars, S'.apply body⟩ =
    let result := Scheme.openAll w ⟨vars, body⟩
    ⟨result.vars, S'.apply result.body⟩ := by
  induction w generalizing vars body with
  | nil => simp [Scheme.openAll]
  | cons p rest ih =>
    obtain ⟨α, t⟩ := p
    simp only [List.map_cons, Scheme.openAll, List.foldl_cons]
    by_cases hα : α ∈ vars
    · -- α ∈ vars: open fires
      have hopen_orig : Scheme.open α t ⟨vars, body⟩ = ⟨vars.removeAll [α], body.substVar α t⟩ := by
        simp [Scheme.open, hα]
      have hopen_new : Scheme.open α (S'.apply t) ⟨vars, S'.apply body⟩ =
          ⟨vars.removeAll [α], (S'.apply body).substVar α (S'.apply t)⟩ := by
        simp [Scheme.open, hα]
      rw [hopen_orig, hopen_new]
      rw [← Subst.apply_substVar_comm S' α t body (hdom α hα) (hrange α hα)]
      apply ih
      · intro β hβ
        have : β ∈ vars := by simp [List.removeAll] at hβ; exact hβ.1
        exact hdom β this
      · intro β hβ
        have : β ∈ vars := by simp [List.removeAll] at hβ; exact hβ.1
        exact hrange β this
    · -- α ∉ vars: open is no-op
      have hopen_orig : Scheme.open α t ⟨vars, body⟩ = ⟨vars, body⟩ := by
        simp [Scheme.open, hα]
      have hopen_new : Scheme.open α (S'.apply t) ⟨vars, S'.apply body⟩ = ⟨vars, S'.apply body⟩ := by
        simp [Scheme.open, hα]
      rw [hopen_orig, hopen_new]
      exact ih vars body hdom hrange

private theorem Subst.apply_filter_eq_of_dom {S : Subst} {vars : List Nat} (τ : Ty)
    (hdom : ∀ α ∈ vars, S.find? α = none) :
    Subst.apply (S.filter (fun p => decide (p.1 ∉ vars))) τ = S.apply τ := by
  induction τ using Ty.ind' with
  | hvar m =>
    simp only [Subst.apply]
    by_cases hm : m ∈ vars
    · rw [filter_find?_none_of_mem hm, hdom m hm]
    · rw [filter_find?_eq_of_notin hm]
  | hcon name args ih =>
    simp only [Subst.apply, List.attach_map_val]; congr 1
    induction args <;> simp_all

private theorem Scheme.isInstanceOf_apply (S : Subst) (σ : Scheme) (τ : Ty) (n : Nat)
    (hinst : σ.isInstanceOf τ)
    (hfresh : ∀ α ∈ σ.vars, α < n)
    (hrange : ∀ α ∈ σ.vars, α ∉ substFreeVars S)
    (hdom : ∀ α ∈ σ.vars, S.find? α = none) :
    (S.applyScheme σ).isInstanceOf (S.apply τ) := by
  obtain ⟨w, hw⟩ := hinst
  simp only [Scheme.isInstanceOf]
  let S' : Subst := S.filter (fun p => decide (p.1 ∉ σ.vars))
  let w' := w.map (fun p => (p.1, S'.apply p.2))
  refine ⟨w', ?_⟩
  show Scheme.openAll w' (S.applyScheme σ) = Scheme.mono (S.apply τ)
  simp only [Subst.applyScheme]
  have hcomm := openAll_apply_comm S' w σ.vars σ.body
    (fun α hα => filter_find?_none_of_mem hα)
    (fun α hα => filter_substFreeVars_subset (hrange α hα))
  rw [hcomm, hw]
  simp only [Scheme.mono]
  congr 1
  exact Subst.apply_filter_eq_of_dom τ hdom

---------------------------------------------------------------------
-- Helper: ctxCompat lifts through applyAExpr under freshness
---------------------------------------------------------------------

theorem AExpr.ctxCompat_applyAExpr (S : Subst) (ae : AExpr) (Γ : Ctx) (n : Nat)
    (hfreshV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hrangeV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ substFreeVars S)
    (hrangeO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ substFreeVars S)
    (hdomV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, S.find? α = none)
    (hdomO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, S.find? α = none)
    (h : ae.ctxCompat Γ) :
    (S.applyAExpr ae).ctxCompat (S.applyCtx Γ) := by
  induction ae with
  | bvar _ => trivial
  | fvar t x =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    obtain ⟨σ, hfind, hinst⟩ := h
    rw [Subst.applyCtx_vars_find?, hfind]
    exact ⟨S.applyScheme σ, rfl, Scheme.isInstanceOf_apply S σ t n hinst (hfreshV x σ hfind) (hrangeV x σ hfind) (hdomV x σ hfind)⟩
  | op t f =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    obtain ⟨σ, hfind, hinst⟩ := h
    simp only [Subst.applyCtx, Map.find?_fmap, hfind]
    exact ⟨S.applyScheme σ, rfl, Scheme.isInstanceOf_apply S σ t n hinst (hfreshO f σ hfind) (hrangeO f σ hfind) (hdomO f σ hfind)⟩
  | const _ => trivial
  | app _ _ _ _ ihf iha =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    exact ⟨ihf h.1, iha h.2⟩
  | abs _ _ ih =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    exact ih h
  | ite _ _ _ _ ihc iht ihf =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | eq _ _ _ iha ihb =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    exact ⟨iha h.1, ihb h.2⟩
  | quant _ _ _ ih =>
    simp only [Subst.applyAExpr, AExpr.ctxCompat] at *
    exact ih h

---------------------------------------------------------------------
-- Helper: applyScheme composes under domain/range disjointness
---------------------------------------------------------------------

private theorem filter_pred_conv (vars : List Nat) (S : Subst) :
    S.filter (fun (v, _) => v ∉ vars) = S.filter (fun p => decide (p.1 ∉ vars)) := by
  congr 1

private theorem apply_filter_compose_eq_var (S₂ S₁ : Subst) (vars : List Nat) (v : Nat)
    (hdom : ∀ α ∈ vars, S₁.find? α = none)
    (hrange : ∀ α ∈ vars, α ∉ substFreeVars S₁) :
    Subst.apply (S₂.filter (fun p => decide (p.1 ∉ vars)))
      (Subst.apply (S₁.filter (fun p => decide (p.1 ∉ vars))) (.var v)) =
    Subst.apply ((S₂.compose S₁).filter (fun p => decide (p.1 ∉ vars))) (.var v) := by
  by_cases hv : v ∈ vars
  · -- v is a bound var: all filters kill it
    have h1 := filter_find?_none_of_mem (S := S₁) hv
    have h2 := filter_find?_none_of_mem (S := S₂) hv
    have h3 := filter_find?_none_of_mem (S := S₂.compose S₁) hv
    simp only [Subst.apply, h1, h2, h3]
  · -- v is free: filters are transparent
    have h1 := filter_find?_eq_of_notin (S := S₁) (vars := vars) hv
    have h3 := filter_find?_eq_of_notin (S := S₂.compose S₁) (vars := vars) hv
    rw [Subst.apply, h1]
    cases hfv : Map.find? S₁ v with
    | none =>
      -- S₁ doesn't touch v
      have h2 := filter_find?_eq_of_notin (S := S₂) (vars := vars) hv
      rw [Subst.apply, h2]
      rw [Subst.apply, h3]
      -- compose: since S₁.find? v = none, (S₂∘S₁).find? v = S₂.find? v
      congr 1
      simp only [Subst.compose, Map.find?_append', Map.find?_fmap', hfv]
      simp [Option.or]
    | some τ' =>
      -- S₁ maps v to τ': LHS applies S₂' to τ', RHS is S₂.apply τ'
      -- First show S₂'.apply τ' = S₂.apply τ' (bound vars ∉ τ'.freeVars)
      have hτ'_clean : ∀ α ∈ vars, α ∉ τ'.freeVars := fun α hα habs =>
        hrange α hα (substFreeVars_mem (Map.find?_some_mem_values hfv) habs)
      rw [Subst.apply_filter_eq τ' hτ'_clean]
      -- RHS: (S₂∘S₁).find? v = some (S₂.apply τ')
      rw [Subst.apply, h3]
      show Subst.apply S₂ τ' = match Map.find? (S₂.compose S₁) v with | some τ => τ | none => Ty.var v
      simp only [Subst.compose, Map.find?_append', Map.find?_fmap', hfv]
      simp [Option.or]

private theorem apply_filter_compose_eq (S₂ S₁ : Subst) (vars : List Nat) (τ : Ty)
    (hdom : ∀ α ∈ vars, S₁.find? α = none)
    (hrange : ∀ α ∈ vars, α ∉ substFreeVars S₁) :
    Subst.apply (S₂.filter (fun p => decide (p.1 ∉ vars)))
      (Subst.apply (S₁.filter (fun p => decide (p.1 ∉ vars))) τ) =
    Subst.apply ((S₂.compose S₁).filter (fun p => decide (p.1 ∉ vars))) τ := by
  induction τ using Ty.ind' with
  | hvar v => exact apply_filter_compose_eq_var S₂ S₁ vars v hdom hrange
  | hcon name args ih =>
    simp only [Subst.apply, List.attach_map_val, List.map_map]
    congr 1; apply List.map_congr_left; intro t ht; exact ih t ht

private theorem Subst.applyScheme_compose_eq (S₂ S₁ : Subst) (σ : Scheme)
    (hdom : ∀ α ∈ σ.vars, S₁.find? α = none)
    (hrange : ∀ α ∈ σ.vars, α ∉ substFreeVars S₁) :
    S₂.applyScheme (S₁.applyScheme σ) = (S₂.compose S₁).applyScheme σ := by
  unfold Subst.applyScheme
  simp only [filter_pred_conv]
  congr 1
  exact apply_filter_compose_eq S₂ S₁ σ.vars σ.body hdom hrange

---------------------------------------------------------------------
-- Helper: ctxCompat transfers from sequential applyCtx to composed
---------------------------------------------------------------------

theorem ctxCompat_applyCtx_compose (ae : AExpr) (S₂ S₁ : Subst) (Γ : Ctx)
    (hdomV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, S₁.find? α = none)
    (hdomO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, S₁.find? α = none)
    (hrangeV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ substFreeVars S₁)
    (hrangeO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ substFreeVars S₁)
    (h : ae.ctxCompat (S₂.applyCtx (S₁.applyCtx Γ))) :
    ae.ctxCompat ((S₂.compose S₁).applyCtx Γ) := by
  induction ae with
  | bvar _ => trivial
  | fvar t x =>
    simp only [AExpr.ctxCompat] at *
    obtain ⟨σ', hfind, hinst⟩ := h
    rw [Subst.applyCtx_vars_find?] at hfind ⊢
    rw [Subst.applyCtx_vars_find?] at hfind
    cases hv : Γ.vars.find? x with
    | none => simp [hv] at hfind
    | some σ₀ =>
      simp [hv] at hfind
      -- hfind : S₂.applyScheme (S₁.applyScheme σ₀) = σ'
      subst hfind
      simp [hv]
      rw [← Subst.applyScheme_compose_eq S₂ S₁ σ₀ (hdomV x σ₀ hv) (hrangeV x σ₀ hv)]
      exact hinst
  | op t f =>
    simp only [AExpr.ctxCompat] at *
    obtain ⟨σ', hfind, hinst⟩ := h
    simp only [Subst.applyCtx, Map.find?_fmap] at hfind ⊢
    cases hv : Γ.ops.find? f with
    | none => simp [hv] at hfind
    | some σ₀ =>
      simp [hv] at hfind
      subst hfind
      simp [hv]
      rw [← Subst.applyScheme_compose_eq S₂ S₁ σ₀ (hdomO f σ₀ hv) (hrangeO f σ₀ hv)]
      exact hinst
  | const _ => trivial
  | app _ _ _ _ ihf iha => exact ⟨ihf h.1, iha h.2⟩
  | abs _ _ ih => exact ih h
  | ite _ _ _ _ ihc iht ihf => exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | eq _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | quant _ _ _ ih => exact ih h

---------------------------------------------------------------------
-- Helper: W is monotone in the counter
---------------------------------------------------------------------

theorem W_mono (h : W Γ e n = .ok (S, ae, n')) : n ≤ n' := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Scheme.instantiate]
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Scheme.instantiate]
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; omega
  | case4 Γ n body α => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have := ih hv₁; omega
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have h₁ := ih₁ hv₁; have h₂ := ih₂ _ _ hv₂; omega
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    dsimp only at hvt hvf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hc := ihc hvc; have ht := iht _ _ _ hvt; have hf := ihf _ _ _ _ hvf; omega
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have h₁ := ih₁ hv₁; have h₂ := ih₂ _ _ hv₂; omega
  | case8 Γ n k body => -- quant
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have := ih hv₁; omega
  | case9 => contradiction

---------------------------------------------------------------------
-- Helper: freshness through applyCtx
---------------------------------------------------------------------

theorem freshness_applyCtx_vars (S : Subst) (Γ : Ctx) (n m : Nat)
    (hle : n ≤ m)
    (hfresh : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n) :
    ∀ x σ, (S.applyCtx Γ).vars.find? x = some σ → ∀ α ∈ σ.vars, α < m := by
  intro x σ hfind α hα
  rw [Subst.applyCtx_vars_find?] at hfind
  cases hv : Γ.vars.find? x with
  | none => simp [hv] at hfind
  | some σ₀ =>
    simp [hv] at hfind; subst hfind
    simp [Subst.applyScheme_vars] at hα
    exact Nat.lt_of_lt_of_le (hfresh x σ₀ hv α hα) hle

theorem freshness_applyCtx_ops (S : Subst) (Γ : Ctx) (n m : Nat)
    (hle : n ≤ m)
    (hfresh : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n) :
    ∀ f σ, (S.applyCtx Γ).ops.find? f = some σ → ∀ α ∈ σ.vars, α < m := by
  intro f σ hfind α hα
  simp [Subst.applyCtx, Map.find?_fmap] at hfind
  cases hv : Γ.ops.find? f with
  | none => simp [hv] at hfind
  | some σ₀ =>
    simp [hv] at hfind; subst hfind
    simp [Subst.applyScheme_vars] at hα
    exact Nat.lt_of_lt_of_le (hfresh f σ₀ hv α hα) hle

---------------------------------------------------------------------
-- Helper: unify domain/range disjointness (stated here, proved later)
---------------------------------------------------------------------

/-- Helper: find? on a cons with a different key passes through. -/
private theorem Map.find?_cons_ne' (S : Subst) (n : Nat) (v : Ty) (α : Nat)
    (hne : n ≠ α) : Map.find? ((n, v) :: S) α = Map.find? S α := by
  simp [Map.find?, hne]

/-- Domain disjointness for unifyCore: strong induction on constraint size. -/
private theorem unifyCore_domDisjoint_aux (m : Nat) :
    ∀ cs S (r : ValidSubst cs S) α,
    Constraints.size cs ≤ m →
    unifyCore cs S = .ok r → α ∉ Constraints.vars cs → S.find? α = none →
    r.subst.find? α = none := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro cs S r α hsize hcore hfresh hfind
    match cs with
    | [] =>
      simp only [unifyCore, Except.ok.injEq] at hcore; cases hcore; exact hfind
    | c :: cs' =>
      simp only [unifyCore, bind, Except.bind] at hcore
      split at hcore
      · simp at hcore
      · rename_i r₁ hr₁
        split at hcore
        · simp at hcore
        · rename_i r₂ hr₂
          simp only [Except.ok.injEq] at hcore; cases hcore
          have hfc : α ∉ Constraint.vars c :=
            fun hmem => hfresh (by simp [Constraints.vars]; left; exact hmem)
          have hfcs : α ∉ Constraints.vars cs' :=
            fun hmem => hfresh (by simp [Constraints.vars]; right; exact hmem)
          have hc_ge : Constraint.size c ≥ 2 := by
            have h1 := Ty.size_pos c.1; have h2 := Ty.size_pos c.2
            simp [Constraint.size]; omega
          -- r₁.subst.find? α = none: case analysis on c
          have hr₁_find : r₁.subst.find? α = none := by
            match c with
            | (.var n, t) =>
              have hne : n ≠ α := by
                intro heq; subst heq; exact hfc (by simp [Constraint.vars, Ty.freeVars])
              simp only [unifyOne] at hr₁
              split at hr₁
              · simp only [Except.ok.injEq] at hr₁; cases hr₁; exact hfind
              · split at hr₁
                · simp at hr₁
                · simp only [Except.ok.injEq] at hr₁; cases hr₁
                  rw [Map.find?_cons_ne' S n _ α hne]; exact hfind
            | (.con sn sas, .var n) =>
              have hne : n ≠ α := by
                intro heq; subst heq; exact hfc (by simp [Constraint.vars, Ty.freeVars])
              simp only [unifyOne] at hr₁
              split at hr₁
              · simp only [Except.ok.injEq] at hr₁; cases hr₁; exact hfind
              · split at hr₁
                · simp at hr₁
                · simp only [Except.ok.injEq] at hr₁; cases hr₁
                  rw [Map.find?_cons_ne' S n _ α hne]; exact hfind
            | (.con name as, .con name' bs) =>
              -- unifyOne calls unifyCore (as.zip bs) S
              -- Revert hr₁ and case-split on unifyCore result
              revert hr₁
              simp only [unifyOne]
              split
              · rename_i hcond
                intro hr₁
                -- hr₁ is about match unifyCore (as.zip bs) S with ...
                -- Case split on unifyCore (as.zip bs) S
                generalize huc : unifyCore (as.zip bs) S = uc at hr₁
                match uc, hr₁ with
                | .ok r', hr₁ =>
                  simp only [Except.ok.injEq] at hr₁; cases hr₁
                  have hzip_fresh : α ∉ Constraints.vars (as.zip bs) := by
                    intro hmem
                    have hsub := Constraints.vars_zip_subset as bs hmem
                    simp [Constraint.vars, Ty.vars_con] at hfc
                    simp [List.mem_append] at hsub
                    rcases hsub with h | h
                    · exact hfc.1 h
                    · exact hfc.2 h
                  have hzip_lt : Constraints.size (as.zip bs) < m := by
                    have hzip_eq := Constraints.size_zip_eq hcond.2
                    simp [Constraints.size, Constraint.size, Ty.size] at hsize
                    omega
                  exact ih _ hzip_lt (as.zip bs) S r' α (Nat.le.refl) huc hzip_fresh hfind
                | .error _, hr₁ => simp at hr₁
              · intro hr₁; simp at hr₁
          -- Constraints.size cs' < m
          have hcs'_lt : Constraints.size cs' < m := by
            simp [Constraints.size, Constraint.size] at hsize
            have := Ty.size_pos c.1; have := Ty.size_pos c.2; omega
          exact ih _ hcs'_lt cs' r₁.subst r₂ α (Nat.le.refl) hr₂ hfcs hr₁_find

/-- If α is not free in either input, unify's output does not map α. -/
theorem unify_domDisjoint (h : unify s t = .ok S) (α : Nat)
    (hs : α ∉ s.freeVars) (ht : α ∉ t.freeVars) :
    S.find? α = none := by
  simp only [unify, Except.map] at h
  split at h
  · simp at h
  · rename_i r hr
    simp only [Except.ok.injEq] at h; subst h
    have hfind : Map.find? Subst.id α = none := by simp [Subst.id, Map.find?]
    match s, t with
    | .var n, t =>
      have hne : n ≠ α := by
        intro heq; subst heq; exact hs (by simp [Ty.freeVars])
      simp only [unifyOne] at hr
      split at hr
      · simp only [Except.ok.injEq] at hr; cases hr; exact hfind
      · split at hr
        · simp at hr
        · simp only [Except.ok.injEq] at hr; cases hr
          rw [Map.find?_cons_ne' _ n _ α hne]; exact hfind
    | .con sn sas, .var n =>
      have hne : n ≠ α := by
        intro heq; subst heq; exact ht (by simp [Ty.freeVars])
      simp only [unifyOne] at hr
      split at hr
      · simp only [Except.ok.injEq] at hr; cases hr; exact hfind
      · split at hr
        · simp at hr
        · simp only [Except.ok.injEq] at hr; cases hr
          rw [Map.find?_cons_ne' _ n _ α hne]; exact hfind
    | .con name as, .con name' bs =>
      revert hr
      simp only [unifyOne]
      split
      · rename_i hcond
        intro hr
        generalize huc : unifyCore (as.zip bs) Subst.id = uc at hr
        match uc, hr with
        | .ok r', hr =>
          simp only [Except.ok.injEq] at hr; cases hr
          have hzip_fresh : α ∉ Constraints.vars (as.zip bs) := by
            intro hmem
            have hsub := Constraints.vars_zip_subset as bs hmem
            simp [List.mem_append] at hsub
            rcases hsub with h | h
            · exact hs (by rw [Ty.vars_con]; exact h)
            · exact ht (by rw [Ty.vars_con]; exact h)
          exact unifyCore_domDisjoint_aux _ (as.zip bs) Subst.id r' α (Nat.le.refl) huc hzip_fresh hfind
        | .error _, hr => simp at hr
      · intro hr; simp at hr

/-- Free vars of an arrow type are the union of the component free vars. -/
@[simp] theorem Ty.freeVars_arrow (a b : Ty) :
    (Ty.arrow a b).freeVars = a.freeVars ++ b.freeVars := by
  simp [Ty.arrow, Ty.vars_con, Ty.varsOfList]

/-- If α is not free in either input, α is not in unify's output range. -/
theorem unify_rangeDisjoint (h : unify s t = .ok S) (α : Nat)
    (hs : α ∉ s.freeVars) (ht : α ∉ t.freeVars) :
    α ∉ substFreeVars S := by
  simp only [unify, Except.map] at h
  split at h
  · simp at h
  · rename_i r hr
    simp only [Except.ok.injEq] at h; subst h
    intro hmem
    have hbounded := r.bounded hmem
    simp [Constraints.vars, Constraint.vars, Subst.id, substFreeVars, Map.values,
          List.mem_append] at hbounded
    rcases hbounded with h | h
    · exact hs h
    · exact ht h

---------------------------------------------------------------------
-- Helper: tighter bound on S.apply freeVars
---------------------------------------------------------------------

private theorem apply_freeVars_disjoint (S : Subst) :
    ∀ (t : Ty) (v : Nat), v ∈ (S.apply t).freeVars →
      (v ∈ t.freeVars ∧ S.find? v = none) ∨ v ∈ substFreeVars S := by
  intro t
  induction t using Ty.ind' with
  | hvar m =>
    intro v hv
    simp [Subst.apply] at hv
    split at hv
    · rename_i τ hfind
      right; exact substFreeVars_mem (Map.find?_some_mem_values hfind) hv
    · rename_i hfind
      simp [Ty.freeVars] at hv; subst hv
      left; exact ⟨by simp [Ty.freeVars], hfind⟩
  | hcon name args ih =>
    intro v hv
    simp [Subst.apply, Ty.freeVars] at hv
    obtain ⟨_, ⟨t₀, ht₀_mem, rfl⟩, hv_t⟩ := hv
    rcases ih t₀ ht₀_mem v hv_t with ⟨h₁, h₂⟩ | h
    · left; constructor
      · show v ∈ (Ty.con name args).freeVars
        unfold Ty.freeVars; exact List.mem_flatMap.mpr ⟨⟨t₀, ht₀_mem⟩, List.mem_attach _ _, h₁⟩
      · exact h₂
    · right; exact h

---------------------------------------------------------------------
-- Helper: instantiate freeVars are either scheme freeVars or ≥ n
---------------------------------------------------------------------

private theorem mapIdx_substFreeVars_ge (vars : List Nat) (n : Nat) :
    ∀ v ∈ substFreeVars (vars.mapIdx fun i α => (α, Ty.var (n + i))), n ≤ v := by
  induction vars generalizing n with
  | nil => simp [List.mapIdx_nil, substFreeVars, Map.values]
  | cons β rest ih =>
    intro v hv
    rw [List.mapIdx_cons] at hv
    simp only [substFreeVars, Map.values, List.flatMap_cons, List.mem_append] at hv
    rcases hv with hv | hv
    · simp [Ty.freeVars] at hv; subst hv; omega
    · have heq : (fun (i : Nat) (α : Nat) => (α, Ty.var (n + (i + 1)))) =
                 (fun (i : Nat) (α : Nat) => (α, Ty.var ((n + 1) + i))) := by
        funext i α; congr 1; congr 1; omega
      rw [heq] at hv
      have := ih (n + 1) v hv
      omega

private theorem mapIdx_find?_mem (vars : List Nat) (n : Nat) (v : Nat) (hv : v ∈ vars) :
    Map.find? (vars.mapIdx fun i α => (α, Ty.var (n + i))) v ≠ none := by
  induction vars generalizing n with
  | nil => simp at hv
  | cons β rest ih =>
    rw [List.mapIdx_cons]
    simp only [Map.find?]
    cases hv with
    | head => simp
    | tail _ h =>
      split
      · simp
      · have heq : (fun (i : Nat) (α : Nat) => (α, Ty.var (n + (i + 1)))) =
                   (fun (i : Nat) (α : Nat) => (α, Ty.var ((n + 1) + i))) := by
          funext i α; congr 1; congr 1; omega
        rw [heq]; exact ih (n + 1) h

private theorem instantiate_freeVars_bounded (σ : Scheme) (n : Nat) :
    ∀ v ∈ (σ.instantiate n).1.freeVars, v ∈ Scheme.freeVars σ ∨ n ≤ v := by
  intro v hv
  simp only [Scheme.instantiate] at hv
  have hd := apply_freeVars_disjoint (σ.vars.mapIdx fun i α => (α, Ty.var (n + i))) σ.body v hv
  rcases hd with ⟨hbody, hfind_none⟩ | hsfv
  · left; simp [Scheme.freeVars, List.mem_filter]
    exact ⟨hbody, fun hv_vars => absurd hfind_none (mapIdx_find?_mem σ.vars n v hv_vars)⟩
  · right; exact mapIdx_substFreeVars_ge σ.vars n v hsfv

---------------------------------------------------------------------
-- Helper: freeVarsCtx membership under addVar / applyCtx (or-form)
---------------------------------------------------------------------

private theorem freeVarsCtx_addVar_or {Γ : Ctx} {x : String} {σ : Scheme} {α : Nat}
    (h : α ∈ Scheme.freeVarsCtx (Γ.addVar x σ)) :
    α ∈ Scheme.freeVarsCtx Γ ∨ α ∈ Scheme.freeVars σ := by
  simp only [Scheme.freeVarsCtx, Ctx.addVar, List.mem_append] at h
  rcases h with h | h
  · rw [List.mem_flatMap] at h; obtain ⟨σ', hσ'_mem, hα_mem⟩ := h
    have hsub := Map.insert_values Γ.vars (key := x) (val := σ) hσ'_mem
    simp only [List.mem_cons] at hsub
    rcases hsub with rfl | h
    · right; exact hα_mem
    · left; simp only [Scheme.freeVarsCtx, List.mem_append]
      left; exact List.mem_flatMap.mpr ⟨σ', h, hα_mem⟩
  · left; simp only [Scheme.freeVarsCtx, List.mem_append]; right; exact h

---------------------------------------------------------------------
-- Helpers for freeVarsCtx under addVar / applyCtx (moved before aux)
---------------------------------------------------------------------

private theorem freeVarsCtx_addVar_notin {Γ : Ctx} {x : String} {σ : Scheme} {α : Nat}
    (hctx : α ∉ Scheme.freeVarsCtx Γ) (hσ : α ∉ Scheme.freeVars σ) :
    α ∉ Scheme.freeVarsCtx (Γ.addVar x σ) := by
  intro hmem
  simp only [Scheme.freeVarsCtx, Ctx.addVar, List.mem_append] at hmem
  rcases hmem with h | h
  · rw [List.mem_flatMap] at h; obtain ⟨σ', hσ'_mem, hα_mem⟩ := h
    have hsub := Map.insert_values Γ.vars (key := x) (val := σ) hσ'_mem
    simp only [List.mem_cons] at hsub
    rcases hsub with rfl | h
    · exact hσ hα_mem
    · apply hctx; simp only [Scheme.freeVarsCtx, List.mem_append]
      left; exact List.mem_flatMap.mpr ⟨σ', h, hα_mem⟩
  · apply hctx; simp only [Scheme.freeVarsCtx, List.mem_append]; right; exact h

private theorem applyScheme_freeVars_subset {S : Subst} {σ : Scheme} {α : Nat}
    (hσ : α ∉ Scheme.freeVars σ) (hS : α ∉ substFreeVars S) :
    α ∉ Scheme.freeVars (S.applyScheme σ) := by
  intro hmem
  simp only [Subst.applyScheme, Scheme.freeVars, List.mem_filter, decide_eq_true_eq] at hmem
  obtain ⟨hmem_body, hvars⟩ := hmem
  rcases Ty.vars_apply_subset (S.filter (fun p => decide (p.1 ∉ σ.vars))) σ.body α hmem_body with h | ⟨_, τ, hfind, hατ, _⟩
  · exact hσ (by simp only [Scheme.freeVars, List.mem_filter, decide_eq_true_eq]; exact ⟨h, hvars⟩)
  · exact hS (substFreeVars_mem (Map.values_filter_subset (Map.find?_some_mem_values hfind)) hατ)

private theorem fmap_values_mem {m : Map α β} {f : β → γ} {v : γ}
    (h : v ∈ Map.values (m.fmap f)) : ∃ u ∈ Map.values m, v = f u := by
  induction m with
  | nil => simp [Map.fmap, Map.values] at h
  | cons p rest ih =>
    simp [Map.fmap, Map.values] at h
    rcases h with rfl | h
    · exact ⟨p.2, .head .., rfl⟩
    · obtain ⟨u, hu, rfl⟩ := ih h
      exact ⟨u, .tail _ hu, rfl⟩

private theorem freeVarsCtx_applyCtx_notin {S : Subst} {Γ : Ctx} {α : Nat}
    (hctx : α ∉ Scheme.freeVarsCtx Γ) (hS : α ∉ substFreeVars S) :
    α ∉ Scheme.freeVarsCtx (S.applyCtx Γ) := by
  intro hmem
  simp only [Scheme.freeVarsCtx, Subst.applyCtx, List.mem_append] at hmem
  have aux : ∀ (m : Map String Scheme),
      α ∈ (m.fmap (S.applyScheme ·)).values.flatMap Scheme.freeVars →
      α ∈ m.values.flatMap Scheme.freeVars ∨ α ∈ substFreeVars S := by
    intro m hm
    rw [List.mem_flatMap] at hm; obtain ⟨σ', hσ'_mem, hα_mem⟩ := hm
    obtain ⟨σ, hσ_mem, rfl⟩ := fmap_values_mem hσ'_mem
    by_cases hσ_free : α ∈ Scheme.freeVars σ
    · left; exact List.mem_flatMap.mpr ⟨σ, hσ_mem, hσ_free⟩
    · right; exact absurd hα_mem (applyScheme_freeVars_subset hσ_free hS)
  rcases hmem with h | h
  · rcases aux Γ.vars h with h | h
    · exact hctx (by simp only [Scheme.freeVarsCtx, List.mem_append]; left; exact h)
    · exact hS h
  · rcases aux Γ.ops h with h | h
    · exact hctx (by simp only [Scheme.freeVarsCtx, List.mem_append]; right; exact h)
    · exact hS h

private theorem freeVarsCtx_applyCtx_or {S : Subst} {Γ : Ctx} {α : Nat}
    (h : α ∈ Scheme.freeVarsCtx (S.applyCtx Γ)) :
    α ∈ Scheme.freeVarsCtx Γ ∨ α ∈ substFreeVars S := by
  by_cases h₁ : α ∈ Scheme.freeVarsCtx Γ
  · left; exact h₁
  · by_cases h₂ : α ∈ substFreeVars S
    · right; exact h₂
    · exact absurd h (freeVarsCtx_applyCtx_notin h₁ h₂)

/-- If α is not in the range of either substitution, it is not in the range of their composition. -/
private theorem substFreeVars_compose (S₁ S₂ : Subst) (α : Nat)
    (h₁ : α ∉ substFreeVars S₁) (h₂ : α ∉ substFreeVars S₂) :
    α ∉ substFreeVars (S₂.compose S₁) := by
  induction S₁ with
  | nil =>
    simp only [Subst.compose, Map.fmap, List.map_nil, List.nil_append]
    exact h₂
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    simp only [substFreeVars_cons, List.mem_append, not_or] at h₁
    obtain ⟨hv, hrest⟩ := h₁
    have ih' := ih hrest
    simp only [Subst.compose, Map.fmap, List.map_cons]
    rw [List.cons_append]
    simp only [substFreeVars_cons, List.mem_append, not_or]
    constructor
    · intro hmem
      have := vars_apply_subset_freeVars S₂ v hmem
      simp only [List.mem_append] at this
      exact this.elim hv h₂
    · exact ih'

/-- If neither component maps α, the composition doesn't either. -/
private theorem compose_find?_none (S₂ S₁ : Subst) (α : Nat)
    (h₁ : S₁.find? α = none) (h₂ : S₂.find? α = none) :
    (S₂.compose S₁).find? α = none := by
  simp only [Subst.compose, Map.find?_append', Map.find?_fmap', h₁, h₂]
  simp [Option.map, Option.or]

---------------------------------------------------------------------
-- Strengthened induction: tyOf freeVars bounded + substFreeVars bounded
---------------------------------------------------------------------

private theorem W_tyVarsBounded_weak_aux
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (h : W Γ e n = .ok (S, ae, n')) :
    (∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ) ∧
    (∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ substFreeVars S) := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hfind
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    -- Extract find? result
    have hfind' : Γ.vars.find? x = some σ := by
      revert hfind; simp only [Option.elim]; split <;> simp_all
    constructor
    · intro α hα
      rcases instantiate_freeVars_bounded σ n α hα with hfv | hge
      · right; simp only [Scheme.freeVarsCtx, List.mem_append]
        left; exact List.mem_flatMap.mpr ⟨σ, Map.find?_mem_values Γ.vars hfind', hfv⟩
      · left; exact hge
    · intro α _ _; simp [Subst.id, substFreeVars, Map.values]
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hfind
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfind' : Γ.ops.find? f = some σ := by
      revert hfind; simp only [Option.elim]; split <;> simp_all
    constructor
    · intro α hα
      rcases instantiate_freeVars_bounded σ n α hα with hfv | hge
      · right; simp only [Scheme.freeVarsCtx, List.mem_append]
        right; exact List.mem_flatMap.mpr ⟨σ, Map.find?_mem_values Γ.ops hfind', hfv⟩
      · left; exact hge
    · intro α _ _; simp [Subst.id, substFreeVars, Map.values]
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    constructor
    · intro α hα; cases c <;> simp [AExpr.tyOf, Ty.bool, Ty.int, Ty.freeVars] at hα
    · intro α _ _; simp [Subst.id, substFreeVars, Map.values]
  | case4 Γ n body α' => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨hS_eq, hae_eq, hn_eq⟩ := h; subst hS_eq; subst hae_eq; subst hn_eq
    have hfreshVars' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hfind β hβ; simp only [Ctx.addVar] at hfind
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hfind; cases hfind; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hfind; exact Nat.lt_succ_of_lt (hfreshVars x' σ hfind β hβ)
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hfind β hβ; simp [Ctx.addVar] at hfind; exact Nat.lt_succ_of_lt (hfreshOps f σ hfind β hβ)
    have ⟨ihA, ihB⟩ := ih hfreshVars' hfreshOps' hv₁
    constructor
    · -- (A): ae.tyOf = Ty.arrow (S₁.apply (Ty.var n)) ae₁.tyOf
      intro α hα
      simp [AExpr.tyOf, Ty.freeVars_arrow, List.mem_append] at hα
      rcases hα with hα_apply | hα_ae₁
      · -- α ∈ (S₁.apply (Ty.var n)).freeVars
        have hd := apply_freeVars_disjoint S₁ (Ty.var n) α hα_apply
        rcases hd with ⟨hbody, _⟩ | hsfv
        · simp [Ty.freeVars] at hbody; subst hbody; left; exact Nat.le.refl
        · -- α ∈ substFreeVars S₁: use IH(B) contrapositive
          by_cases hα_lt : α < n + 1
          · by_cases hα_ctx' : α ∈ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n)))
            · rcases freeVarsCtx_addVar_or hα_ctx' with h | h
              · right; exact h
              · simp [Scheme.freeVars, Scheme.mono, Ty.freeVars, List.mem_filter] at h
                subst h; left; exact Nat.le.refl
            · exact absurd hsfv (ihB α hα_lt hα_ctx')
          · left; omega
      · -- α ∈ ae₁.tyOf.freeVars: use IH(A)
        rcases ihA α hα_ae₁ with h | h
        · left; omega
        · rcases freeVarsCtx_addVar_or h with h | h
          · right; exact h
          · -- α ∈ Scheme.freeVars (mono α'), where α' = Ty.var n (definitional)
            simp only [Scheme.freeVars, Scheme.mono] at h
            simp only [List.filter, List.mem_nil_iff, not_false_eq_true, decide_true, Bool.true_eq] at h
            -- h : α ∈ α'.freeVars. Try simp [Ty.freeVars] to reduce α'.freeVars
            simp [Ty.freeVars] at h
            -- h : α ∈ α'.freeVars where α' = Ty.var n (let binding)
            -- Use show to convert
            have : α ∈ (Ty.var n).freeVars := h
            simp [Ty.freeVars] at this; subst this; left; exact Nat.le.refl
    · -- (B): α < n → α ∉ freeVarsCtx Γ → α ∉ substFreeVars S₁
      intro α hα hα_ctx
      have hα_ctx' : α ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
        intro hmem
        rcases freeVarsCtx_addVar_or hmem with h | h
        · exact hα_ctx h
        · -- α ∈ Scheme.freeVars (mono (Ty.var n)) means α ∈ [n], so α = n
          have : α ∈ [n] := by
            simp only [Scheme.freeVars, Scheme.mono, Ty.freeVars] at h
            simpa [List.filter] using h
          simp at this; omega
      exact ihB α (Nat.lt_succ_of_lt hα) hα_ctx'
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have ⟨ihA₁, ihB₁⟩ := ih₁ hfreshVars hfreshOps hv₁
    have hmono₁ := W_mono hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have ⟨ihA₂, ihB₂⟩ := ih₂ _ _ hfV₂ hfO₂ hv₂
    have hmono₂ := W_mono hv₂
    -- Conversion helper: substFreeVars S → n ≤ · ∨ · ∈ freeVarsCtx Γ
    have convB₁ : ∀ v, v ∈ substFreeVars S₁ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n
      · by_cases hctx : v ∈ Scheme.freeVarsCtx Γ
        · right; exact hctx
        · exact absurd hv (ihB₁ v hlt hctx)
      · left; omega
    have convB₂ : ∀ v, v ∈ substFreeVars S₂ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n₁
      · by_cases hctx₂ : v ∈ Scheme.freeVarsCtx (S₁.applyCtx Γ)
        · rcases freeVarsCtx_applyCtx_or hctx₂ with h | h
          · right; exact h
          · exact convB₁ v h
        · exact absurd hv (ihB₂ v hlt hctx₂)
      · left; omega
    -- Helper: α ∉ ae₁.tyOf.freeVars when α < n ∧ α ∉ freeVarsCtx Γ
    have hα_ae₁_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₁.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA₁ α hmem with h | h
      · omega
      · exact hctx h
    have hα_ae₂_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₂.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA₂ α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · rcases freeVarsCtx_applyCtx_or h with h | h
        · exact hctx h
        · exact (ihB₁ α hlt hctx) h
    constructor
    · -- (A): ae.tyOf free vars bounded
      intro α hα
      -- Establish ae.tyOf = S₃.apply (Ty.var n₂) via unify_sound
      have hunify := unify_sound hS₃
      -- hunify : S₃.apply (S₂.apply ae₁.tyOf) = S₃.apply (Ty.arrow ae₂.tyOf (Ty.var n₂))
      -- S₃.apply (Ty.arrow ae₂.tyOf (Ty.var n₂)) = Ty.arrow (S₃.apply ae₂.tyOf) (S₃.apply (Ty.var n₂))
      -- ae.tyOf = match fnTy with | .con "→" [_, r] => r | t => t
      -- where fnTy = S₃.apply (S₂.apply ae₁.tyOf) = Ty.con "→" [S₃.apply ae₂.tyOf, S₃.apply (Ty.var n₂)]
      -- So ae.tyOf = S₃.apply (Ty.var n₂)
      have hfnTy : S₃.apply (S₂.apply ae₁.tyOf) = Ty.arrow (S₃.apply ae₂.tyOf) (S₃.apply (.var n₂)) := by
        rw [hunify]; simp [Ty.arrow, Subst.apply]
      -- Use conv to rewrite inside the match
      conv at hα => rw [show AExpr.tyOf _ = (match S₃.apply (S₂.apply ae₁.tyOf) with
        | .con "→" [_, r] => r | t => t) from rfl]
      rw [hfnTy] at hα
      simp only [Ty.arrow] at hα
      -- Now hα : α ∈ (S₃.apply (Ty.var n₂)).freeVars
      rcases apply_freeVars_disjoint S₃ (.var n₂) α hα with ⟨hbody, _⟩ | hsfv
      · simp [Ty.freeVars] at hbody; subst hbody; left; exact Nat.le_trans hmono₁ hmono₂
      · -- α ∈ substFreeVars S₃
        -- By unify_rangeDisjoint contrapositive: α ∈ (S₂.apply ae₁.tyOf).freeVars ∨ α ∈ (Ty.arrow ae₂.tyOf (Ty.var n₂)).freeVars
        by_cases hα_lhs : α ∈ (S₂.apply ae₁.tyOf).freeVars
        · rcases apply_freeVars_disjoint S₂ ae₁.tyOf α hα_lhs with ⟨h₁, _⟩ | h₂
          · exact ihA₁ α h₁
          · exact convB₂ α h₂
        · by_cases hα_rhs : α ∈ (Ty.arrow ae₂.tyOf (.var n₂)).freeVars
          · simp [Ty.freeVars_arrow, List.mem_append] at hα_rhs
            rcases hα_rhs with h | h
            · rcases ihA₂ α h with h | h
              · left; exact Nat.le_trans hmono₁ h
              · rcases freeVarsCtx_applyCtx_or h with h | h
                · right; exact h
                · exact convB₁ α h
            · simp [Ty.freeVars] at h; subst h; left; exact Nat.le_trans hmono₁ hmono₂
          · exact absurd hsfv (unify_rangeDisjoint hS₃ α hα_lhs hα_rhs)
    · -- (B): substFreeVars (S₃.compose (S₂.compose S₁)) bounded
      intro α hα hα_ctx
      have hrange₁ := ihB₁ α hα hα_ctx
      have hα_ctx₂ := freeVarsCtx_applyCtx_notin hα_ctx hrange₁
      have hrange₂ := ihB₂ α (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx₂
      have hα_lhs : α ∉ (S₂.apply ae₁.tyOf).freeVars := fun hmem =>
        (Ty.vars_apply_subset S₂ ae₁.tyOf α hmem).elim (hα_ae₁_notin α hα hα_ctx)
          (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₂ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
      have hα_rhs : α ∉ (Ty.arrow ae₂.tyOf (.var n₂)).freeVars := by
        simp only [Ty.freeVars_arrow, List.mem_append, not_or]; constructor
        · exact hα_ae₂_notin α hα hα_ctx
        · intro hmem; simp [Ty.freeVars] at hmem
          exact absurd hmem (Nat.ne_of_lt (Nat.lt_of_lt_of_le hα (Nat.le_trans hmono₁ hmono₂)))
      have hrange₃ := unify_rangeDisjoint hS₃ α hα_lhs hα_rhs
      exact substFreeVars_compose (S₂.compose S₁) S₃ α
        (substFreeVars_compose S₁ S₂ α hrange₁ hrange₂) hrange₃
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    dsimp only at hvt hvf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have ⟨ihA_c, ihB_c⟩ := ihc hfreshVars hfreshOps hvc
    have hmono₁ := W_mono hvc
    have hfV_t := freshness_applyCtx_vars (S₂.compose S₁) Γ n n₁ hmono₁ hfreshVars
    have hfO_t := freshness_applyCtx_ops (S₂.compose S₁) Γ n n₁ hmono₁ hfreshOps
    have ⟨ihA_t, ihB_t⟩ := iht _ _ _ hfV_t hfO_t hvt
    have hmono₂ := W_mono hvt
    have hfV_f := freshness_applyCtx_vars (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshVars
    have hfO_f := freshness_applyCtx_ops (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshOps
    have ⟨ihA_f, ihB_f⟩ := ihf _ _ _ _ hfV_f hfO_f hvf
    -- Conversion helpers: substFreeVars Sᵢ → n ≤ · ∨ · ∈ freeVarsCtx Γ
    have convB₁ : ∀ v, v ∈ substFreeVars S₁ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n
      · by_cases hctx : v ∈ Scheme.freeVarsCtx Γ
        · right; exact hctx
        · exact absurd hv (ihB_c v hlt hctx)
      · left; omega
    have convB₂ : ∀ v, v ∈ substFreeVars S₂ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n
      · by_cases hctx : v ∈ Scheme.freeVarsCtx Γ
        · right; exact hctx
        · have hv_aec : v ∉ aec.tyOf.freeVars := fun hmem =>
            (ihA_c v hmem).elim (fun h => by omega) hctx
          exact absurd hv (unify_rangeDisjoint hS₂ v hv_aec (by simp [Ty.bool, Ty.freeVars]))
      · left; omega
    have convB_t : ∀ v, v ∈ substFreeVars S₃ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n
      · by_cases hctx : v ∈ Scheme.freeVarsCtx Γ
        · right; exact hctx
        · exfalso
          have hr₁ := ihB_c v hlt hctx
          have hv_aec : v ∉ aec.tyOf.freeVars := fun hmem =>
            (ihA_c v hmem).elim (fun h => by omega) hctx
          have hr₂ := unify_rangeDisjoint hS₂ v hv_aec (by simp [Ty.bool, Ty.freeVars])
          have hr₂₁ := substFreeVars_compose S₁ S₂ v hr₁ hr₂
          have hctx_t := freeVarsCtx_applyCtx_notin hctx hr₂₁
          exact ihB_t v (Nat.lt_of_lt_of_le hlt hmono₁) hctx_t hv
      · left; omega
    have convB_f : ∀ v, v ∈ substFreeVars S₄ → n ≤ v ∨ v ∈ Scheme.freeVarsCtx Γ := by
      intro v hv; by_cases hlt : v < n
      · by_cases hctx : v ∈ Scheme.freeVarsCtx Γ
        · right; exact hctx
        · exfalso
          have hr₁ := ihB_c v hlt hctx
          have hv_aec : v ∉ aec.tyOf.freeVars := fun hmem =>
            (ihA_c v hmem).elim (fun h => by omega) hctx
          have hr₂ := unify_rangeDisjoint hS₂ v hv_aec (by simp [Ty.bool, Ty.freeVars])
          have hr₂₁ := substFreeVars_compose S₁ S₂ v hr₁ hr₂
          have hctx_t := freeVarsCtx_applyCtx_notin hctx hr₂₁
          have hr₃ := ihB_t v (Nat.lt_of_lt_of_le hlt hmono₁) hctx_t
          have hr₃₂₁ := substFreeVars_compose (S₂.compose S₁) S₃ v hr₂₁ hr₃
          have hctx_f := freeVarsCtx_applyCtx_notin hctx hr₃₂₁
          exact ihB_f v (Nat.lt_of_lt_of_le hlt (Nat.le_trans hmono₁ hmono₂)) hctx_f hv
      · left; omega
    -- Helper: α ∉ ae.tyOf.freeVars when α < n ∧ α ∉ freeVarsCtx Γ
    have hα_aec_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aec.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA_c α hmem with h | h
      · omega
      · exact hctx h
    have hα_aet_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aet.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA_t α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · rcases freeVarsCtx_applyCtx_or h with h | h
        · exact hctx h
        · exact (fun hr => by
            have hr₁ := ihB_c α hlt hctx
            have hv_aec := hα_aec_notin α hlt hctx
            have hr₂ := unify_rangeDisjoint hS₂ α hv_aec (by simp [Ty.bool, Ty.freeVars])
            exact substFreeVars_compose S₁ S₂ α hr₁ hr₂ hr) h
    have hα_aef_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aef.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA_f α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt (Nat.le_trans hmono₁ hmono₂)) h
      · rcases freeVarsCtx_applyCtx_or h with h | h
        · exact hctx h
        · exact (fun hr => by
            have hr₁ := ihB_c α hlt hctx
            have hv_aec := hα_aec_notin α hlt hctx
            have hr₂ := unify_rangeDisjoint hS₂ α hv_aec (by simp [Ty.bool, Ty.freeVars])
            have hr₂₁ := substFreeVars_compose S₁ S₂ α hr₁ hr₂
            have hctx_t := freeVarsCtx_applyCtx_notin hctx hr₂₁
            have hr₃ := ihB_t α (Nat.lt_of_lt_of_le hlt hmono₁) hctx_t
            exact substFreeVars_compose (S₂.compose S₁) S₃ α hr₂₁ hr₃ hr) h
    constructor
    · -- (A): ae.tyOf = S₅.apply aef.tyOf, so α ∈ (S₅.apply aef.tyOf).freeVars
      intro α hα
      -- AExpr.tyOf (.ite τ ..) = τ = S₅.apply aef.tyOf
      simp only [AExpr.tyOf] at hα
      rcases apply_freeVars_disjoint S₅ aef.tyOf α hα with ⟨hbody, _⟩ | hsfv
      · -- α ∈ aef.tyOf.freeVars
        rcases ihA_f α hbody with h | h
        · left; exact Nat.le_trans (Nat.le_trans hmono₁ hmono₂) h
        · rcases freeVarsCtx_applyCtx_or h with h | h
          · right; exact h
          · -- α ∈ substFreeVars (S₃∘S₂∘S₁)
            by_cases hlt : α < n
            · by_cases hctx : α ∈ Scheme.freeVarsCtx Γ
              · right; exact hctx
              · exfalso
                have hr₁ := ihB_c α hlt hctx
                have hv_aec := hα_aec_notin α hlt hctx
                have hr₂ := unify_rangeDisjoint hS₂ α hv_aec (by simp [Ty.bool, Ty.freeVars])
                have hr₂₁ := substFreeVars_compose S₁ S₂ α hr₁ hr₂
                have hctx_t := freeVarsCtx_applyCtx_notin hctx hr₂₁
                have hr₃ := ihB_t α (Nat.lt_of_lt_of_le hlt hmono₁) hctx_t
                exact substFreeVars_compose (S₂.compose S₁) S₃ α hr₂₁ hr₃ h
            · left; omega
      · -- α ∈ substFreeVars S₅: S₅ from unify (S₄.apply aet.tyOf) aef.tyOf
        by_cases hα_lhs : α ∈ (S₄.apply aet.tyOf).freeVars
        · rcases apply_freeVars_disjoint S₄ aet.tyOf α hα_lhs with ⟨h₁, _⟩ | h₂
          · -- α ∈ aet.tyOf.freeVars
            rcases ihA_t α h₁ with h | h
            · left; exact Nat.le_trans hmono₁ h
            · rcases freeVarsCtx_applyCtx_or h with h | h
              · right; exact h
              · -- α ∈ substFreeVars (S₂∘S₁)
                by_cases hlt : α < n
                · by_cases hctx : α ∈ Scheme.freeVarsCtx Γ
                  · right; exact hctx
                  · exfalso
                    have hr₁ := ihB_c α hlt hctx
                    have hv_aec := hα_aec_notin α hlt hctx
                    have hr₂ := unify_rangeDisjoint hS₂ α hv_aec (by simp [Ty.bool, Ty.freeVars])
                    exact substFreeVars_compose S₁ S₂ α hr₁ hr₂ h
                · left; omega
          · -- α ∈ substFreeVars S₄
            exact convB_f α h₂
        · by_cases hα_rhs : α ∈ aef.tyOf.freeVars
          · rcases ihA_f α hα_rhs with h | h
            · left; exact Nat.le_trans (Nat.le_trans hmono₁ hmono₂) h
            · rcases freeVarsCtx_applyCtx_or h with h | h
              · right; exact h
              · by_cases hlt : α < n
                · by_cases hctx : α ∈ Scheme.freeVarsCtx Γ
                  · right; exact hctx
                  · exfalso
                    have hr₁ := ihB_c α hlt hctx
                    have hv_aec := hα_aec_notin α hlt hctx
                    have hr₂ := unify_rangeDisjoint hS₂ α hv_aec (by simp [Ty.bool, Ty.freeVars])
                    have hr₂₁ := substFreeVars_compose S₁ S₂ α hr₁ hr₂
                    have hctx_t := freeVarsCtx_applyCtx_notin hctx hr₂₁
                    have hr₃ := ihB_t α (Nat.lt_of_lt_of_le hlt hmono₁) hctx_t
                    exact substFreeVars_compose (S₂.compose S₁) S₃ α hr₂₁ hr₃ h
                · left; omega
          · exact absurd hsfv (unify_rangeDisjoint hS₅ α hα_lhs hα_rhs)
    · -- (B): substFreeVars (S₅∘S₄∘S₃∘S₂∘S₁) bounded
      intro α hα hα_ctx
      have hrange₁ := ihB_c α hα hα_ctx
      have hα_aec := hα_aec_notin α hα hα_ctx
      have hrange₂ := unify_rangeDisjoint hS₂ α hα_aec (by simp [Ty.bool, Ty.freeVars])
      have hrange₂₁ := substFreeVars_compose S₁ S₂ α hrange₁ hrange₂
      have hα_ctx_t := freeVarsCtx_applyCtx_notin hα_ctx hrange₂₁
      have hrange₃ := ihB_t α (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx_t
      have hrange₃₂₁ := substFreeVars_compose (S₂.compose S₁) S₃ α hrange₂₁ hrange₃
      have hα_ctx_f := freeVarsCtx_applyCtx_notin hα_ctx hrange₃₂₁
      have hrange₄ := ihB_f α (Nat.lt_of_lt_of_le hα (Nat.le_trans hmono₁ hmono₂)) hα_ctx_f
      have hα_aet := hα_aet_notin α hα hα_ctx
      have hα_lhs₅ : α ∉ (S₄.apply aet.tyOf).freeVars := fun hmem =>
        (Ty.vars_apply_subset S₄ aet.tyOf α hmem).elim hα_aet
          (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₄ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
      have hα_aef := hα_aef_notin α hα hα_ctx
      have hrange₅ := unify_rangeDisjoint hS₅ α hα_lhs₅ hα_aef
      have hrange₄₃₂₁ := substFreeVars_compose (S₃.compose (S₂.compose S₁)) S₄ α hrange₃₂₁ hrange₄
      exact substFreeVars_compose (S₄.compose (S₃.compose (S₂.compose S₁))) S₅ α hrange₄₃₂₁ hrange₅
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have ⟨_, ihB₁⟩ := ih₁ hfreshVars hfreshOps hv₁
    have hmono₁ := W_mono hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have ⟨ihA₂, ihB₂⟩ := ih₂ _ _ hfV₂ hfO₂ hv₂
    have hα_ae₁_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₁.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases (ih₁ hfreshVars hfreshOps hv₁).1 α hmem with h | h
      · omega
      · exact hctx h
    have hα_ae₂_notin : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₂.tyOf.freeVars := by
      intro α hlt hctx hmem; rcases ihA₂ α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · rcases freeVarsCtx_applyCtx_or h with h | h
        · exact hctx h
        · exact (ihB₁ α hlt hctx) h
    constructor
    · -- (A): ae.tyOf = .bool, freeVars = []
      intro α hα; simp [AExpr.tyOf, Ty.bool, Ty.freeVars] at hα
    · -- (B)
      intro α hα hα_ctx
      have hrange₁ := ihB₁ α hα hα_ctx
      have hα_ctx₂ := freeVarsCtx_applyCtx_notin hα_ctx hrange₁
      have hrange₂ := ihB₂ α (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx₂
      have hα_lhs : α ∉ (S₂.apply ae₁.tyOf).freeVars := fun hmem =>
        (Ty.vars_apply_subset S₂ ae₁.tyOf α hmem).elim (hα_ae₁_notin α hα hα_ctx)
          (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₂ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
      have hrange₃ := unify_rangeDisjoint hS₃ α hα_lhs (hα_ae₂_notin α hα hα_ctx)
      exact substFreeVars_compose (S₂.compose S₁) S₃ α
        (substFreeVars_compose S₁ S₂ α hrange₁ hrange₂) hrange₃
  | case8 Γ n k body => -- quant
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    split at h <;> try contradiction
    rename_i _ S₂ hS₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfreshVars' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hfind β hβ; simp only [Ctx.addVar] at hfind
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hfind; cases hfind; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hfind; exact Nat.lt_succ_of_lt (hfreshVars x' σ hfind β hβ)
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hfind β hβ; simp [Ctx.addVar] at hfind; exact Nat.lt_succ_of_lt (hfreshOps f σ hfind β hβ)
    have ⟨ihA, ihB⟩ := ih hfreshVars' hfreshOps' hv₁
    constructor
    · -- (A): ae.tyOf = .bool, freeVars = []
      intro α hα; simp [AExpr.tyOf, Ty.bool, Ty.freeVars] at hα
    · -- (B)
      intro α hα hα_ctx
      have hα_ctx' : α ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
        intro hmem
        rcases freeVarsCtx_addVar_or hmem with h | h
        · exact hα_ctx h
        · have : α ∈ (Ty.var n).freeVars := by
            simp only [Scheme.freeVars, Scheme.mono] at h
            simp at h; exact h
          simp [Ty.freeVars] at this; omega
      have hrange₁ := ihB α (Nat.lt_succ_of_lt hα) hα_ctx'
      have hα_ae₁ : α ∉ ae₁.tyOf.freeVars := fun hmem =>
        (ihA α hmem).elim (fun h => by omega) hα_ctx'
      have hrange₂ := unify_rangeDisjoint hS₂ α hα_ae₁ (by simp [Ty.bool, Ty.freeVars])
      exact substFreeVars_compose S₁ S₂ α hrange₁ hrange₂
  | case9 => contradiction

/-- Free vars of the inferred type are either ≥ n or come from the context's free type vars. -/
theorem W_tyVarsBounded_weak
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (h : W Γ e n = .ok (S, ae, n')) :
    ∀ α ∈ ae.tyOf.freeVars, n ≤ α ∨ α ∈ Scheme.freeVarsCtx Γ :=
  (W_tyVarsBounded_weak_aux hfreshVars hfreshOps h).1

/-- Free vars of the inferred type are ≥ the input counter (requires context freshness). -/
theorem W_tyVarsBounded
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
    (h : W Γ e n = .ok (S, ae, n')) :
    ∀ α ∈ ae.tyOf.freeVars, n ≤ α := by
  intro α hα
  have := W_tyVarsBounded_weak hfreshVars hfreshOps h α hα
  rcases this with h | h
  · exact h
  · exact hctxFreeVars α h

---------------------------------------------------------------------
-- Helper: W substitution domain/range disjointness (pointwise)
---------------------------------------------------------------------

private theorem W_domRangeDisjoint
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (h : W Γ e n = .ok (S, ae, n'))
    {α : Nat} (hα : α < n) (hα_ctx : α ∉ Scheme.freeVarsCtx Γ) :
    S.find? α = none ∧ α ∉ substFreeVars S := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [Subst.id, Map.find?], by simp [Subst.id, substFreeVars, Map.values]⟩
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [Subst.id, Map.find?], by simp [Subst.id, substFreeVars, Map.values]⟩
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp [Subst.id, Map.find?], by simp [Subst.id, substFreeVars, Map.values]⟩
  | case4 Γ n body α' => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfreshVars' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hfind β hβ; simp only [Ctx.addVar] at hfind
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hfind; cases hfind; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hfind; exact Nat.lt_succ_of_lt (hfreshVars x' σ hfind β hβ)
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hfind β hβ; simp [Ctx.addVar] at hfind; exact Nat.lt_succ_of_lt (hfreshOps f σ hfind β hβ)
    exact ih hfreshVars' hfreshOps' hv₁ (Nat.lt_succ_of_lt hα)
      (freeVarsCtx_addVar_notin hα_ctx (by
        show α ∉ Scheme.freeVars (Scheme.mono (Ty.var n))
        simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]
        exact Nat.ne_of_lt hα))
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have ⟨hdom₁, hrange₁⟩ := ih₁ hfreshVars hfreshOps hv₁ hα hα_ctx
    have hmono₁ := W_mono hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have hα_ctx₂ := freeVarsCtx_applyCtx_notin hα_ctx hrange₁
    have ⟨hdom₂, hrange₂⟩ := ih₂ _ _ hfV₂ hfO₂ hv₂ (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx₂
    have hα_ae₁ : α ∉ ae₁.tyOf.freeVars := fun hmem =>
      (W_tyVarsBounded_weak hfreshVars hfreshOps hv₁ α hmem).elim (fun h => by omega) hα_ctx
    have hα_lhs : α ∉ (S₂.apply ae₁.tyOf).freeVars := fun hmem =>
      (Ty.vars_apply_subset S₂ ae₁.tyOf α hmem).elim hα_ae₁
        (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₂ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
    have hα_rhs : α ∉ (Ty.arrow ae₂.tyOf (.var n₂)).freeVars := by
      simp only [Ty.freeVars_arrow, List.mem_append, not_or]; constructor
      · exact fun hmem => (W_tyVarsBounded_weak hfV₂ hfO₂ hv₂ α hmem).elim
          (fun h => absurd (Nat.lt_of_lt_of_le hα hmono₁) (Nat.not_lt.mpr h)) hα_ctx₂
      · intro hmem; simp [Ty.freeVars] at hmem; exact absurd hmem (Nat.ne_of_lt (Nat.lt_of_lt_of_le hα (Nat.le_trans hmono₁ (W_mono hv₂))))
    have hdom₃ := unify_domDisjoint hS₃ α hα_lhs hα_rhs
    have hrange₃ := unify_rangeDisjoint hS₃ α hα_lhs hα_rhs
    exact ⟨compose_find?_none S₃ (S₂.compose S₁) α (compose_find?_none S₂ S₁ α hdom₁ hdom₂) hdom₃,
           substFreeVars_compose (S₂.compose S₁) S₃ α (substFreeVars_compose S₁ S₂ α hrange₁ hrange₂) hrange₃⟩
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    dsimp only at hvt hvf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    -- S₁
    have ⟨hdom₁, hrange₁⟩ := ihc hfreshVars hfreshOps hvc hα hα_ctx
    -- S₂ (unify aec.tyOf .bool)
    have hα_aec : α ∉ aec.tyOf.freeVars := by
      exact fun hmem => (W_tyVarsBounded_weak hfreshVars hfreshOps hvc α hmem).elim (fun h => by omega) hα_ctx
    have hdom₂ := unify_domDisjoint hS₂ α hα_aec (by simp [Ty.bool, Ty.freeVars])
    have hrange₂ := unify_rangeDisjoint hS₂ α hα_aec (by simp [Ty.bool, Ty.freeVars])
    have hdom₂₁ := compose_find?_none S₂ S₁ α hdom₁ hdom₂
    have hrange₂₁ := substFreeVars_compose S₁ S₂ α hrange₁ hrange₂
    -- S₃
    have hmono₁ := W_mono hvc
    have hfV_t := freshness_applyCtx_vars (S₂.compose S₁) Γ n n₁ hmono₁ hfreshVars
    have hfO_t := freshness_applyCtx_ops (S₂.compose S₁) Γ n n₁ hmono₁ hfreshOps
    have hα_ctx_t := freeVarsCtx_applyCtx_notin hα_ctx hrange₂₁
    have ⟨hdom₃, hrange₃⟩ := iht _ _ _ hfV_t hfO_t hvt (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx_t
    have hdom₃₂₁ := compose_find?_none S₃ (S₂.compose S₁) α hdom₂₁ hdom₃
    have hrange₃₂₁ := substFreeVars_compose (S₂.compose S₁) S₃ α hrange₂₁ hrange₃
    -- S₄
    have hmono₂ := W_mono hvt
    have hfV_f := freshness_applyCtx_vars (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshVars
    have hfO_f := freshness_applyCtx_ops (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshOps
    have hα_ctx_f := freeVarsCtx_applyCtx_notin hα_ctx hrange₃₂₁
    have ⟨hdom₄, hrange₄⟩ := ihf _ _ _ _ hfV_f hfO_f hvf (Nat.lt_of_lt_of_le hα (Nat.le_trans hmono₁ hmono₂)) hα_ctx_f
    -- S₅ (unify)
    have hα_aet : α ∉ aet.tyOf.freeVars := by
      exact fun hmem => (W_tyVarsBounded_weak hfV_t hfO_t hvt α hmem).elim (fun h => by omega) hα_ctx_t
    have hα_aef : α ∉ aef.tyOf.freeVars := by
      exact fun hmem => (W_tyVarsBounded_weak hfV_f hfO_f hvf α hmem).elim (fun h => by omega) hα_ctx_f
    have hα_lhs₅ : α ∉ (S₄.apply aet.tyOf).freeVars := fun hmem =>
      (Ty.vars_apply_subset S₄ aet.tyOf α hmem).elim hα_aet
        (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₄ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
    have hdom₅ := unify_domDisjoint hS₅ α hα_lhs₅ hα_aef
    have hrange₅ := unify_rangeDisjoint hS₅ α hα_lhs₅ hα_aef
    have hdom₄₃₂₁ := compose_find?_none S₄ (S₃.compose (S₂.compose S₁)) α hdom₃₂₁ hdom₄
    have hrange₄₃₂₁ := substFreeVars_compose (S₃.compose (S₂.compose S₁)) S₄ α hrange₃₂₁ hrange₄
    exact ⟨compose_find?_none S₅ (S₄.compose (S₃.compose (S₂.compose S₁))) α hdom₄₃₂₁ hdom₅,
           substFreeVars_compose (S₄.compose (S₃.compose (S₂.compose S₁))) S₅ α hrange₄₃₂₁ hrange₅⟩
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have ⟨hdom₁, hrange₁⟩ := ih₁ hfreshVars hfreshOps hv₁ hα hα_ctx
    have hmono₁ := W_mono hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have hα_ctx₂ := freeVarsCtx_applyCtx_notin hα_ctx hrange₁
    have ⟨hdom₂, hrange₂⟩ := ih₂ _ _ hfV₂ hfO₂ hv₂ (Nat.lt_of_lt_of_le hα hmono₁) hα_ctx₂
    have hα_ae₁ : α ∉ ae₁.tyOf.freeVars := by
      exact fun hmem => (W_tyVarsBounded_weak hfreshVars hfreshOps hv₁ α hmem).elim (fun h => by omega) hα_ctx
    have hα_lhs : α ∉ (S₂.apply ae₁.tyOf).freeVars := fun hmem =>
      (Ty.vars_apply_subset S₂ ae₁.tyOf α hmem).elim hα_ae₁
        (fun ⟨_, τ, hfind, hατ, _⟩ => hrange₂ (substFreeVars_mem (Map.find?_some_mem_values hfind) hατ))
    have hα_ae₂ : α ∉ ae₂.tyOf.freeVars := by
      exact fun hmem => (W_tyVarsBounded_weak hfV₂ hfO₂ hv₂ α hmem).elim (fun h => by omega) hα_ctx₂
    have hdom₃ := unify_domDisjoint hS₃ α hα_lhs hα_ae₂
    have hrange₃ := unify_rangeDisjoint hS₃ α hα_lhs hα_ae₂
    exact ⟨compose_find?_none S₃ (S₂.compose S₁) α (compose_find?_none S₂ S₁ α hdom₁ hdom₂) hdom₃,
           substFreeVars_compose (S₂.compose S₁) S₃ α (substFreeVars_compose S₁ S₂ α hrange₁ hrange₂) hrange₃⟩
  | case8 Γ n k body => -- quant
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    split at h <;> try contradiction
    rename_i _ S₂ hS₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfreshVars' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hfind β hβ; simp only [Ctx.addVar] at hfind
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hfind; cases hfind; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hfind; exact Nat.lt_succ_of_lt (hfreshVars x' σ hfind β hβ)
    have hfreshOps' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hfind β hβ; simp [Ctx.addVar] at hfind; exact Nat.lt_succ_of_lt (hfreshOps f σ hfind β hβ)
    have hα_ctx' := freeVarsCtx_addVar_notin (x := x) hα_ctx
      (by show α ∉ Scheme.freeVars (Scheme.mono (Ty.var n))
          simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]
          exact Nat.ne_of_lt hα)
    have ⟨hdom₁, hrange₁⟩ := ih hfreshVars' hfreshOps' hv₁ (Nat.lt_succ_of_lt hα) hα_ctx'
    have hα_ae₁ : α ∉ ae₁.tyOf.freeVars := fun hmem =>
      (W_tyVarsBounded_weak hfreshVars' hfreshOps' hv₁ α hmem).elim
        (fun h => by omega) hα_ctx'
    have hdom₂ := unify_domDisjoint hS₂ α hα_ae₁ (by simp [Ty.bool, Ty.freeVars])
    have hrange₂ := unify_rangeDisjoint hS₂ α hα_ae₁ (by simp [Ty.bool, Ty.freeVars])
    exact ⟨compose_find?_none S₂ S₁ α hdom₁ hdom₂,
           substFreeVars_compose S₁ S₂ α hrange₁ hrange₂⟩
  | case9 => contradiction

---------------------------------------------------------------------
-- Helper: W substitution domain/range disjointness
---------------------------------------------------------------------

/-- W's output substitution does not map variables below the input counter. -/
theorem W_domDisjoint
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
    (h : W Γ e n = .ok (S, ae, n')) :
    ∀ α, α < n → S.find? α = none := by
  intro α hα
  exact (W_domRangeDisjoint hfreshVars hfreshOps h hα (fun hmem => Nat.not_le.mpr hα (hctxFreeVars α hmem))).1

/-- W's output substitution range does not mention variables below the input counter. -/
theorem W_rangeDisjoint
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
    (h : W Γ e n = .ok (S, ae, n')) :
    ∀ α, α < n → α ∉ substFreeVars S := by
  intro α hα
  exact (W_domRangeDisjoint hfreshVars hfreshOps h hα (fun hmem => Nat.not_le.mpr hα (hctxFreeVars α hmem))).2

---------------------------------------------------------------------
-- Auxiliary helpers for W_ctxCompat
---------------------------------------------------------------------

private theorem disjV_applyCtx
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hdisjV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ)
    (hW : W Γ e n = .ok (S, ae, n')) :
    ∀ x σ', (S.applyCtx Γ).vars.find? x = some σ' → ∀ α ∈ σ'.vars,
      α ∉ Scheme.freeVarsCtx (S.applyCtx Γ) := by
  intro x σ' hf α hα
  rw [Subst.applyCtx_vars_find?] at hf
  cases hv : Γ.vars.find? x with
  | none => simp [hv] at hf
  | some σ₀ =>
    simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
    exact freeVarsCtx_applyCtx_notin (hdisjV x σ₀ hv α hα)
      (W_domRangeDisjoint hfreshVars hfreshOps hW
        (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2

private theorem disjO_applyCtx
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hdisjO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ)
    (hW : W Γ e n = .ok (S, ae, n')) :
    ∀ f σ', (S.applyCtx Γ).ops.find? f = some σ' → ∀ α ∈ σ'.vars,
      α ∉ Scheme.freeVarsCtx (S.applyCtx Γ) := by
  intro f σ' hf α hα
  simp [Subst.applyCtx, Map.find?_fmap] at hf
  cases hv : Γ.ops.find? f with
  | none => simp [hv] at hf
  | some σ₀ =>
    simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
    exact freeVarsCtx_applyCtx_notin (hdisjO f σ₀ hv α hα)
      (W_domRangeDisjoint hfreshVars hfreshOps hW
        (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2

---------------------------------------------------------------------
-- Main theorem (auxiliary with weaker precondition)
---------------------------------------------------------------------

private theorem W_ctxCompat_aux
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hdisjV : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ)
    (hdisjO : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx Γ)
    (h : W Γ e n = .ok (S, ae, n')):
    ae.ctxCompat (S.applyCtx Γ) := by
  fun_induction W Γ e n generalizing S ae n' with
  | case1 Γ n x => -- fvar
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hfind
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfind' : Γ.vars.find? x = some σ := by
      revert hfind; simp only [Option.elim]; split <;> simp_all
    simp only [Subst.applyCtx_id, AExpr.ctxCompat]
    exact ⟨σ, hfind', Scheme.instantiate_isInstanceOf σ n (hfreshVars x σ hfind')⟩
  | case2 Γ n f => -- op
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i σ hfind
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfind' : Γ.ops.find? f = some σ := by
      revert hfind; simp only [Option.elim]; split <;> simp_all
    simp only [Subst.applyCtx_id, AExpr.ctxCompat]
    exact ⟨σ, hfind', Scheme.instantiate_isInstanceOf σ n (hfreshOps f σ hfind')⟩
  | case3 Γ n c => -- const
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; trivial
  | case4 Γ n body α => -- abs
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfV' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hf β hβ; simp only [Ctx.addVar] at hf
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hf; cases hf; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hf; exact Nat.lt_succ_of_lt (hfreshVars x' σ hf β hβ)
    have hfO' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hf β hβ; simp [Ctx.addVar] at hf; exact Nat.lt_succ_of_lt (hfreshOps f σ hf β hβ)
    have hdV' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
      intro x' σ hf β hβ; simp only [Ctx.addVar] at hf
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hf; cases hf; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hf
        exact freeVarsCtx_addVar_notin (hdisjV x' σ hf β hβ)
          (by simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]; exact Nat.ne_of_lt (hfreshVars x' σ hf β hβ))
    have hdO' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
      intro f σ hf β hβ; simp [Ctx.addVar] at hf
      exact freeVarsCtx_addVar_notin (hdisjO f σ hf β hβ)
        (by simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]; exact Nat.ne_of_lt (hfreshOps f σ hf β hβ))
    have ih_result := ih hfV' hfO' hdV' hdO' hv₁
    rw [Subst.applyCtx_addVar] at ih_result
    exact AExpr.ctxCompat_varClose_addVar _ _ _ _ _ ih_result
  | case5 Γ n e₁ e₂ ih₁ ih₂ => -- app
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hmono₁ := W_mono hv₁; have hmono₂ := W_mono hv₂
    have ih_r₁ := ih₁ hfreshVars hfreshOps hdisjV hdisjO hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have hdV₂ := disjV_applyCtx hfreshVars hfreshOps hdisjV hv₁
    have hdO₂ := disjO_applyCtx hfreshVars hfreshOps hdisjO hv₁
    have ih_r₂ := ih₂ _ _ hfV₂ hfO₂ hdV₂ hdO₂ hv₂
    -- Pointwise dom/range for scheme vars of Γ w.r.t. S₁
    have hdr₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₁.find? α = none ∧ α ∉ substFreeVars S₁ :=
      fun α hlt hctx => W_domRangeDisjoint hfreshVars hfreshOps hv₁ hlt hctx
    -- Pointwise dom/range for scheme vars w.r.t. S₂
    have hdr₂ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₂.find? α = none ∧ α ∉ substFreeVars S₂ := by
      intro α hlt hctx
      exact W_domRangeDisjoint hfV₂ hfO₂ hv₂ (Nat.lt_of_lt_of_le hlt hmono₁)
        (freeVarsCtx_applyCtx_notin hctx (hdr₁ α hlt hctx).2)
    -- Scheme vars not in ae₁.tyOf.freeVars
    have hα_ae₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₁.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfreshVars hfreshOps hv₁ α hmem with h | h
      · omega
      · exact hctx h
    -- Scheme vars not in ae₂.tyOf.freeVars
    have hα_ae₂ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₂.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfV₂ hfO₂ hv₂ α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · exact freeVarsCtx_applyCtx_notin hctx (hdr₁ α hlt hctx).2 h
    -- Scheme vars not in (S₂.apply ae₁.tyOf).freeVars
    have hα_lhs : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ (S₂.apply ae₁.tyOf).freeVars := by
      intro α hlt hctx hmem
      rcases apply_freeVars_disjoint S₂ ae₁.tyOf α hmem with ⟨h, _⟩ | h
      · exact hα_ae₁ α hlt hctx h
      · exact (hdr₂ α hlt hctx).2 h
    -- Scheme vars not in (Ty.arrow ae₂.tyOf (.var n₂)).freeVars
    have hα_rhs : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        α ∉ (Ty.arrow ae₂.tyOf (.var n₂)).freeVars := by
      intro α hlt hctx; simp [Ty.freeVars_arrow, List.mem_append, not_or]
      exact ⟨hα_ae₂ α hlt hctx,
             fun h => by simp [Ty.freeVars] at h; omega⟩
    -- Freshness for S₂.applyCtx (S₁.applyCtx Γ)
    have hfV₃ := freshness_applyCtx_vars S₂ (S₁.applyCtx Γ) n₁ n₂ hmono₂ hfV₂
    have hfO₃ := freshness_applyCtx_ops S₂ (S₁.applyCtx Γ) n₁ n₂ hmono₂ hfO₂
    -- Lift ae₁ through S₂
    have l₁ : (S₂.applyAExpr ae₁).ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₂ ae₁ (S₁.applyCtx Γ) n₁ hfV₂ hfO₂
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        ih_r₁
    -- Lift S₂.applyAExpr ae₁ through S₃
    have l₂ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat (S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₃ (S₂.applyAExpr ae₁) (S₂.applyCtx (S₁.applyCtx Γ)) n₂ hfV₃ hfO₃
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_rhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_rhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_rhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_rhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        l₁
    -- Compose S₃ ∘ S₂ with S₁
    have l₃ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat ((S₃.compose S₂).applyCtx (S₁.applyCtx Γ)) :=
      ctxCompat_applyCtx_compose _ S₃ S₂ (S₁.applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        l₂
    have l₄ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      rw [← Subst.compose_assoc]
      exact ctxCompat_applyCtx_compose _ (S₃.compose S₂) S₁ Γ
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        l₃
    -- Lift ae₂ through S₃
    have r₁ : (S₃.applyAExpr ae₂).ctxCompat (S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₃ ae₂ (S₂.applyCtx (S₁.applyCtx Γ)) n₂ hfV₃ hfO₃
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_rhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_rhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_rhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_rhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        ih_r₂
    have r₂ : (S₃.applyAExpr ae₂).ctxCompat ((S₃.compose S₂).applyCtx (S₁.applyCtx Γ)) :=
      ctxCompat_applyCtx_compose _ S₃ S₂ (S₁.applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        r₁
    have r₃ : (S₃.applyAExpr ae₂).ctxCompat ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      rw [← Subst.compose_assoc]
      exact ctxCompat_applyCtx_compose _ (S₃.compose S₂) S₁ Γ
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        r₂
    exact ⟨l₄, r₃⟩
  | case6 Γ n c t f ihc iht ihf => -- ite
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ vc hvc _ S₂ hS₂ _ vt hvt _ vf hvf _ S₅ hS₅
    obtain ⟨S₁, aec, n₁⟩ := vc; obtain ⟨S₃, aet, n₂⟩ := vt; obtain ⟨S₄, aef, n₃⟩ := vf
    dsimp only at hvt hvf
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hmono₁ := W_mono hvc
    have ih_rc := ihc hfreshVars hfreshOps hdisjV hdisjO hvc
    -- dom/range for S₁ w.r.t. Γ
    have hdr₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₁.find? α = none ∧ α ∉ substFreeVars S₁ :=
      fun α hlt hctx => W_domRangeDisjoint hfreshVars hfreshOps hvc hlt hctx
    -- aec.tyOf bounds
    have hα_aec : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aec.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfreshVars hfreshOps hvc α hmem with h | h
      · omega
      · exact hctx h
    -- dom/range for S₂ (from unify aec.tyOf .bool)
    have hdr₂ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₂.find? α = none ∧ α ∉ substFreeVars S₂ := by
      intro α hlt hctx
      exact ⟨unify_domDisjoint hS₂ α (hα_aec α hlt hctx) (by simp [Ty.bool, Ty.freeVars]),
             unify_rangeDisjoint hS₂ α (hα_aec α hlt hctx) (by simp [Ty.bool, Ty.freeVars])⟩
    -- dom/range for S₂ ∘ S₁
    have hdr₂₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        (S₂.compose S₁).find? α = none ∧ α ∉ substFreeVars (S₂.compose S₁) := by
      intro α hlt hctx
      exact ⟨compose_find?_none S₂ S₁ α (hdr₁ α hlt hctx).1 (hdr₂ α hlt hctx).1,
             substFreeVars_compose S₁ S₂ α (hdr₁ α hlt hctx).2 (hdr₂ α hlt hctx).2⟩
    -- Freshness for (S₂∘S₁).applyCtx Γ
    have hfV_t := freshness_applyCtx_vars (S₂.compose S₁) Γ n n₁ hmono₁ hfreshVars
    have hfO_t := freshness_applyCtx_ops (S₂.compose S₁) Γ n n₁ hmono₁ hfreshOps
    -- Disjointness for (S₂∘S₁).applyCtx Γ
    have hdV_t : ∀ x σ, ((S₂.compose S₁).applyCtx Γ).vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx ((S₂.compose S₁).applyCtx Γ) := by
      intro x σ hf α hα
      rw [Subst.applyCtx_vars_find?] at hf
      cases hv : Γ.vars.find? x with
      | none => simp [hv] at hf
      | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact freeVarsCtx_applyCtx_notin (hdisjV x σ₀ hv α hα) (hdr₂₁ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2
    have hdO_t : ∀ f σ, ((S₂.compose S₁).applyCtx Γ).ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx ((S₂.compose S₁).applyCtx Γ) := by
      intro f σ hf α hα
      simp [Subst.applyCtx, Map.find?_fmap] at hf
      cases hv : Γ.ops.find? f with
      | none => simp [hv] at hf
      | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact freeVarsCtx_applyCtx_notin (hdisjO f σ₀ hv α hα) (hdr₂₁ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2
    have ih_rt := iht _ _ _ hfV_t hfO_t hdV_t hdO_t hvt
    have hmono₂ := W_mono hvt
    -- dom/range for S₃ w.r.t. (S₂∘S₁).applyCtx Γ
    have hdr₃ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₃.find? α = none ∧ α ∉ substFreeVars S₃ := by
      intro α hlt hctx
      exact W_domRangeDisjoint hfV_t hfO_t hvt (Nat.lt_of_lt_of_le hlt hmono₁)
        (freeVarsCtx_applyCtx_notin hctx (hdr₂₁ α hlt hctx).2)
    -- dom/range for S₃ ∘ S₂ ∘ S₁
    have hdr₃₂₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        (S₃.compose (S₂.compose S₁)).find? α = none ∧ α ∉ substFreeVars (S₃.compose (S₂.compose S₁)) := by
      intro α hlt hctx
      exact ⟨compose_find?_none S₃ (S₂.compose S₁) α (hdr₂₁ α hlt hctx).1 (hdr₃ α hlt hctx).1,
             substFreeVars_compose (S₂.compose S₁) S₃ α (hdr₂₁ α hlt hctx).2 (hdr₃ α hlt hctx).2⟩
    -- Freshness for (S₃∘S₂∘S₁).applyCtx Γ
    have hfV_f := freshness_applyCtx_vars (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshVars
    have hfO_f := freshness_applyCtx_ops (S₃.compose (S₂.compose S₁)) Γ n n₂ (Nat.le_trans hmono₁ hmono₂) hfreshOps
    -- Disjointness for (S₃∘S₂∘S₁).applyCtx Γ
    have hdV_f : ∀ x σ, ((S₃.compose (S₂.compose S₁)).applyCtx Γ).vars.find? x = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      intro x σ hf α hα
      rw [Subst.applyCtx_vars_find?] at hf
      cases hv : Γ.vars.find? x with
      | none => simp [hv] at hf
      | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact freeVarsCtx_applyCtx_notin (hdisjV x σ₀ hv α hα) (hdr₃₂₁ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2
    have hdO_f : ∀ f σ, ((S₃.compose (S₂.compose S₁)).applyCtx Γ).ops.find? f = some σ → ∀ α ∈ σ.vars, α ∉ Scheme.freeVarsCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      intro f σ hf α hα
      simp [Subst.applyCtx, Map.find?_fmap] at hf
      cases hv : Γ.ops.find? f with
      | none => simp [hv] at hf
      | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact freeVarsCtx_applyCtx_notin (hdisjO f σ₀ hv α hα) (hdr₃₂₁ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2
    have ih_rf := ihf _ _ _ _ hfV_f hfO_f hdV_f hdO_f hvf
    have hmono₃ := W_mono hvf
    -- dom/range for S₄ w.r.t. Γ
    have hdr₄ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₄.find? α = none ∧ α ∉ substFreeVars S₄ := by
      intro α hlt hctx
      exact W_domRangeDisjoint hfV_f hfO_f hvf (Nat.lt_of_lt_of_le hlt (Nat.le_trans hmono₁ hmono₂))
        (freeVarsCtx_applyCtx_notin hctx (hdr₃₂₁ α hlt hctx).2)
    -- aet/aef type var bounds
    have hα_aet : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aet.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfV_t hfO_t hvt α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · exact freeVarsCtx_applyCtx_notin hctx (hdr₂₁ α hlt hctx).2 h
    have hα_aef : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ aef.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfV_f hfO_f hvf α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt (Nat.le_trans hmono₁ hmono₂)) h
      · exact freeVarsCtx_applyCtx_notin hctx (hdr₃₂₁ α hlt hctx).2 h
    -- S₄.apply aet.tyOf bounds
    have hα_lhs₅ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ (S₄.apply aet.tyOf).freeVars := by
      intro α hlt hctx hmem
      rcases apply_freeVars_disjoint S₄ aet.tyOf α hmem with ⟨h, _⟩ | h
      · exact hα_aet α hlt hctx h
      · exact (hdr₄ α hlt hctx).2 h
    -- dom/range for S₅ (from unify)
    have hdr₅ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₅.find? α = none ∧ α ∉ substFreeVars S₅ := by
      intro α hlt hctx
      exact ⟨unify_domDisjoint hS₅ α (hα_lhs₅ α hlt hctx) (hα_aef α hlt hctx),
             unify_rangeDisjoint hS₅ α (hα_lhs₅ α hlt hctx) (hα_aef α hlt hctx)⟩
    -- dom/range for S₄ ∘ S₃ ∘ S₂ ∘ S₁
    have hdr₄₃₂₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        (S₄.compose (S₃.compose (S₂.compose S₁))).find? α = none ∧ α ∉ substFreeVars (S₄.compose (S₃.compose (S₂.compose S₁))) := by
      intro α hlt hctx
      exact ⟨compose_find?_none S₄ (S₃.compose (S₂.compose S₁)) α (hdr₃₂₁ α hlt hctx).1 (hdr₄ α hlt hctx).1,
             substFreeVars_compose (S₃.compose (S₂.compose S₁)) S₄ α (hdr₃₂₁ α hlt hctx).2 (hdr₄ α hlt hctx).2⟩
    -- Freshness for various composed contexts
    have hfV₁ := freshness_applyCtx_vars S₁ Γ n n₁ hmono₁ hfreshVars
    have hfO₁ := freshness_applyCtx_ops S₁ Γ n n₁ hmono₁ hfreshOps
    have hfV₂₁ := freshness_applyCtx_vars S₂ (S₁.applyCtx Γ) n₁ n₁ (Nat.le_refl _) hfV₁
    have hfO₂₁ := freshness_applyCtx_ops S₂ (S₁.applyCtx Γ) n₁ n₁ (Nat.le_refl _) hfO₁
    have hfV₃₂₁ := freshness_applyCtx_vars S₃ ((S₂.compose S₁).applyCtx Γ) n₁ n₂ hmono₂ hfV_t
    have hfO₃₂₁ := freshness_applyCtx_ops S₃ ((S₂.compose S₁).applyCtx Γ) n₁ n₂ hmono₂ hfO_t
    have hfV₄₃₂₁ := freshness_applyCtx_vars (S₄.compose (S₃.compose (S₂.compose S₁))) Γ n n' (Nat.le_trans (Nat.le_trans hmono₁ hmono₂) hmono₃) hfreshVars
    have hfO₄₃₂₁ := freshness_applyCtx_ops (S₄.compose (S₃.compose (S₂.compose S₁))) Γ n n' (Nat.le_trans (Nat.le_trans hmono₁ hmono₂) hmono₃) hfreshOps
    -- Also need freshness for S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ) for lifting aef
    have hfV₄_on_321 := freshness_applyCtx_vars S₄ ((S₃.compose (S₂.compose S₁)).applyCtx Γ) n₂ n' hmono₃ hfV_f
    have hfO₄_on_321 := freshness_applyCtx_ops S₄ ((S₃.compose (S₂.compose S₁)).applyCtx Γ) n₂ n' hmono₃ hfO_f
    -- Helper: lift through S using ctxCompat_applyAExpr, given range/dom for S w.r.t. Γ's scheme vars
    -- We define inline closures for the 4 range/dom arguments
    -- Lift aec through S₂ on S₁.applyCtx Γ
    have lc₁ : (S₂.applyAExpr aec).ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₂ aec (S₁.applyCtx Γ) n₁ hfV₁ hfO₁
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        ih_rc
    -- Compose S₂ ∘ S₁ for aec
    have lc₂ : (S₂.applyAExpr aec).ctxCompat ((S₂.compose S₁).applyCtx Γ) :=
      ctxCompat_applyCtx_compose _ S₂ S₁ Γ
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lc₁
    -- Lift S₂.applyAExpr aec through S₃ on (S₂∘S₁).applyCtx Γ
    have lc₃ : (S₃.applyAExpr (S₂.applyAExpr aec)).ctxCompat (S₃.applyCtx ((S₂.compose S₁).applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₃ (S₂.applyAExpr aec) ((S₂.compose S₁).applyCtx Γ) n₁ hfV_t hfO_t
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        lc₂
    -- Compose S₃ ∘ (S₂∘S₁) for aec
    have lc₄ : (S₃.applyAExpr (S₂.applyAExpr aec)).ctxCompat ((S₃.compose (S₂.compose S₁)).applyCtx Γ) :=
      ctxCompat_applyCtx_compose _ S₃ (S₂.compose S₁) Γ
        (fun x σ hf α hα => (hdr₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lc₃
    -- Lift through S₄ on (S₃∘S₂∘S₁).applyCtx Γ
    have lc₅ : (S₄.applyAExpr (S₃.applyAExpr (S₂.applyAExpr aec))).ctxCompat (S₄.applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₄ (S₃.applyAExpr (S₂.applyAExpr aec)) ((S₃.compose (S₂.compose S₁)).applyCtx Γ) n₂ hfV_f hfO_f
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        lc₄
    -- Compose S₄ ∘ (S₃∘S₂∘S₁) for aec
    have lc₆ : (S₄.applyAExpr (S₃.applyAExpr (S₂.applyAExpr aec))).ctxCompat ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ) :=
      ctxCompat_applyCtx_compose _ S₄ (S₃.compose (S₂.compose S₁)) Γ
        (fun x σ hf α hα => (hdr₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lc₅
    -- Lift through S₅ on (S₄∘S₃∘S₂∘S₁).applyCtx Γ
    have lc₇ : (S₅.applyAExpr (S₄.applyAExpr (S₃.applyAExpr (S₂.applyAExpr aec)))).ctxCompat (S₅.applyCtx ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₅ _ ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ) n' hfV₄₃₂₁ hfO₄₃₂₁
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        lc₆
    -- Final compose for aec: S₅ ∘ (S₄∘S₃∘S₂∘S₁)
    have lc_final : (S₅.applyAExpr (S₄.applyAExpr (S₃.applyAExpr (S₂.applyAExpr aec)))).ctxCompat ((S₅.compose (S₄.compose (S₃.compose (S₂.compose S₁)))).applyCtx Γ) :=
      ctxCompat_applyCtx_compose _ S₅ (S₄.compose (S₃.compose (S₂.compose S₁))) Γ
        (fun x σ hf α hα => (hdr₄₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₄₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₄₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₄₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lc₇
    -- Lift aet through S₄ on S₃.applyCtx ((S₂∘S₁).applyCtx Γ)
    have lt₁ : (S₄.applyAExpr aet).ctxCompat (S₄.applyCtx (S₃.applyCtx ((S₂.compose S₁).applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₄ aet (S₃.applyCtx ((S₂.compose S₁).applyCtx Γ)) n₂ hfV₃₂₁ hfO₃₂₁
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        ih_rt
    -- Compose S₄ ∘ S₃ on (S₂∘S₁).applyCtx Γ, then (S₄∘S₃) ∘ (S₂∘S₁) on Γ
    have lt₂ : (S₄.applyAExpr aet).ctxCompat ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ) := by
      have step1 := ctxCompat_applyCtx_compose _ S₄ S₃ ((S₂.compose S₁).applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₃ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        lt₁
      -- step1 : ... ((S₄.compose S₃).applyCtx ((S₂.compose S₁).applyCtx Γ))
      have step2 := ctxCompat_applyCtx_compose _ (S₄.compose S₃) (S₂.compose S₁) Γ
        (fun x σ hf α hα => (hdr₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        step1
      -- step2 : ... (((S₄.compose S₃).compose (S₂.compose S₁)).applyCtx Γ)
      rw [Subst.compose_assoc] at step2
      exact step2
    -- Lift aet through S₅
    have lt₃ : (S₅.applyAExpr (S₄.applyAExpr aet)).ctxCompat (S₅.applyCtx ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₅ _ ((S₄.compose (S₃.compose (S₂.compose S₁))).applyCtx Γ) n' hfV₄₃₂₁ hfO₄₃₂₁
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        lt₂
    -- Final compose for aet
    have lt_final : (S₅.applyAExpr (S₄.applyAExpr aet)).ctxCompat ((S₅.compose (S₄.compose (S₃.compose (S₂.compose S₁)))).applyCtx Γ) :=
      ctxCompat_applyCtx_compose _ S₅ (S₄.compose (S₃.compose (S₂.compose S₁))) Γ
        (fun x σ hf α hα => (hdr₄₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₄₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₄₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₄₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lt₃
    -- Lift aef through S₅ (IH gives aef.ctxCompat (S₄.applyCtx ((S₃∘S₂∘S₁).applyCtx Γ)))
    have lf₁ : (S₅.applyAExpr aef).ctxCompat (S₅.applyCtx (S₄.applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₅ aef (S₄.applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ)) n' hfV₄_on_321 hfO₄_on_321
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₅ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        ih_rf
    -- Compose S₅ ∘ S₄ on (S₃∘S₂∘S₁).applyCtx Γ
    have lf₂ : (S₅.applyAExpr aef).ctxCompat ((S₅.compose S₄).applyCtx ((S₃.compose (S₂.compose S₁)).applyCtx Γ)) :=
      ctxCompat_applyCtx_compose _ S₅ S₄ ((S₃.compose (S₂.compose S₁)).applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₄ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        lf₁
    -- Final compose for aef
    have lf_final : (S₅.applyAExpr aef).ctxCompat ((S₅.compose (S₄.compose (S₃.compose (S₂.compose S₁)))).applyCtx Γ) := by
      rw [← Subst.compose_assoc]
      exact ctxCompat_applyCtx_compose _ (S₅.compose S₄) (S₃.compose (S₂.compose S₁)) Γ
        (fun x σ hf α hα => (hdr₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₃₂₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₃₂₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        lf₂
    exact ⟨lc_final, lt_final, lf_final⟩
  | case7 Γ n e₁ e₂ ih₁ ih₂ => -- eq
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i _ v₁ hv₁ _ v₂ hv₂ _ S₃ hS₃
    obtain ⟨S₁, ae₁, n₁⟩ := v₁; obtain ⟨S₂, ae₂, n₂⟩ := v₂
    dsimp only at hv₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hmono₁ := W_mono hv₁; have hmono₂ := W_mono hv₂
    have ih_r₁ := ih₁ hfreshVars hfreshOps hdisjV hdisjO hv₁
    have hfV₂ := freshness_applyCtx_vars S₁ Γ n _ hmono₁ hfreshVars
    have hfO₂ := freshness_applyCtx_ops S₁ Γ n _ hmono₁ hfreshOps
    have hdV₂ := disjV_applyCtx hfreshVars hfreshOps hdisjV hv₁
    have hdO₂ := disjO_applyCtx hfreshVars hfreshOps hdisjO hv₁
    have ih_r₂ := ih₂ _ _ hfV₂ hfO₂ hdV₂ hdO₂ hv₂
    have hdr₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₁.find? α = none ∧ α ∉ substFreeVars S₁ :=
      fun α hlt hctx => W_domRangeDisjoint hfreshVars hfreshOps hv₁ hlt hctx
    have hdr₂ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ →
        S₂.find? α = none ∧ α ∉ substFreeVars S₂ := by
      intro α hlt hctx
      exact W_domRangeDisjoint hfV₂ hfO₂ hv₂ (Nat.lt_of_lt_of_le hlt hmono₁)
        (freeVarsCtx_applyCtx_notin hctx (hdr₁ α hlt hctx).2)
    have hα_ae₁ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₁.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfreshVars hfreshOps hv₁ α hmem with h | h
      · omega
      · exact hctx h
    have hα_ae₂ : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ ae₂.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfV₂ hfO₂ hv₂ α hmem with h | h
      · exact Nat.not_le.mpr (Nat.lt_of_lt_of_le hlt hmono₁) h
      · exact freeVarsCtx_applyCtx_notin hctx (hdr₁ α hlt hctx).2 h
    have hα_lhs : ∀ α, α < n → α ∉ Scheme.freeVarsCtx Γ → α ∉ (S₂.apply ae₁.tyOf).freeVars := by
      intro α hlt hctx hmem
      rcases apply_freeVars_disjoint S₂ ae₁.tyOf α hmem with ⟨h, _⟩ | h
      · exact hα_ae₁ α hlt hctx h
      · exact (hdr₂ α hlt hctx).2 h
    have hfV₃ := freshness_applyCtx_vars S₂ (S₁.applyCtx Γ) _ _ hmono₂ hfV₂
    have hfO₃ := freshness_applyCtx_ops S₂ (S₁.applyCtx Γ) _ _ hmono₂ hfO₂
    -- Lift ae₁ through S₂
    have l₁ : (S₂.applyAExpr ae₁).ctxCompat (S₂.applyCtx (S₁.applyCtx Γ)) :=
      AExpr.ctxCompat_applyAExpr S₂ ae₁ (S₁.applyCtx Γ) n₁ hfV₂ hfO₂
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        ih_r₁
    -- Lift S₂.applyAExpr ae₁ through S₃
    have l₂ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat (S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₃ (S₂.applyAExpr ae₁) (S₂.applyCtx (S₁.applyCtx Γ)) n' hfV₃ hfO₃
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_ae₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_ae₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_ae₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_ae₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        l₁
    -- Compose S₃ ∘ S₂ with S₁
    have l₃ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat ((S₃.compose S₂).applyCtx (S₁.applyCtx Γ)) :=
      ctxCompat_applyCtx_compose _ S₃ S₂ (S₁.applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        l₂
    have l₄ : (S₃.applyAExpr (S₂.applyAExpr ae₁)).ctxCompat ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      rw [← Subst.compose_assoc]
      exact ctxCompat_applyCtx_compose _ (S₃.compose S₂) S₁ Γ
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        l₃
    -- Lift ae₂ through S₃
    have r₁ : (S₃.applyAExpr ae₂).ctxCompat (S₃.applyCtx (S₂.applyCtx (S₁.applyCtx Γ))) :=
      AExpr.ctxCompat_applyAExpr S₃ ae₂ (S₂.applyCtx (S₁.applyCtx Γ)) n' hfV₃ hfO₃
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_ae₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_rangeDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_ae₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)) (hα_ae₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)))
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact unify_domDisjoint hS₃ α (hα_lhs α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)) (hα_ae₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)))
        ih_r₂
    have r₂ : (S₃.applyAExpr ae₂).ctxCompat ((S₃.compose S₂).applyCtx (S₁.applyCtx Γ)) :=
      ctxCompat_applyCtx_compose _ S₃ S₂ (S₁.applyCtx Γ)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).1)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).1)
        (fun x σ hf α hα => by rw [Subst.applyCtx_vars_find?] at hf; cases hv : Γ.vars.find? x with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshVars x σ₀ hv α hα) (hdisjV x σ₀ hv α hα)).2)
        (fun f σ hf α hα => by simp [Subst.applyCtx, Map.find?_fmap] at hf; cases hv : Γ.ops.find? f with | none => simp [hv] at hf | some σ₀ => simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα; exact (hdr₂ α (hfreshOps f σ₀ hv α hα) (hdisjO f σ₀ hv α hα)).2)
        r₁
    have r₃ : (S₃.applyAExpr ae₂).ctxCompat ((S₃.compose (S₂.compose S₁)).applyCtx Γ) := by
      rw [← Subst.compose_assoc]
      exact ctxCompat_applyCtx_compose _ (S₃.compose S₂) S₁ Γ
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).1)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).1)
        (fun x σ hf α hα => (hdr₁ α (hfreshVars x σ hf α hα) (hdisjV x σ hf α hα)).2)
        (fun f σ hf α hα => (hdr₁ α (hfreshOps f σ hf α hα) (hdisjO f σ hf α hα)).2)
        r₂
    exact ⟨l₄, r₃⟩
  | case8 Γ n k body => -- quant (W_ctxCompat_aux)
    rename_i x ih
    simp only [bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i _ v₁ hv₁; obtain ⟨S₁, ae₁, n₁⟩ := v₁
    split at h <;> try contradiction
    rename_i _ S₂ hS₂
    simp only [Except.ok.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hfV' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro x' σ hf β hβ; simp only [Ctx.addVar] at hf
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hf; cases hf; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hf; exact Nat.lt_succ_of_lt (hfreshVars x' σ hf β hβ)
    have hfO' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β < n + 1 := by
      intro f σ hf β hβ; simp [Ctx.addVar] at hf; exact Nat.lt_succ_of_lt (hfreshOps f σ hf β hβ)
    have hdV' : ∀ x' σ, (Γ.addVar x (.mono (.var n))).vars.find? x' = some σ → ∀ β ∈ σ.vars, β ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
      intro x' σ hf β hβ; simp only [Ctx.addVar] at hf
      by_cases hx : x = x'
      · subst hx; rw [Map.find?_insert_self] at hf; cases hf; simp [Scheme.mono] at hβ
      · rw [Map.find?_insert_ne _ _ _ _ hx] at hf
        exact freeVarsCtx_addVar_notin (hdisjV x' σ hf β hβ)
          (by simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]; exact Nat.ne_of_lt (hfreshVars x' σ hf β hβ))
    have hdO' : ∀ f σ, (Γ.addVar x (.mono (.var n))).ops.find? f = some σ → ∀ β ∈ σ.vars, β ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) := by
      intro f σ hf β hβ; simp [Ctx.addVar] at hf
      exact freeVarsCtx_addVar_notin (hdisjO f σ hf β hβ)
        (by simp [Scheme.freeVars, Scheme.mono, Ty.freeVars]; exact Nat.ne_of_lt (hfreshOps f σ hf β hβ))
    have ih_result := ih hfV' hfO' hdV' hdO' hv₁
    -- ae₁.ctxCompat (S₁.applyCtx (Γ.addVar x (.mono (.var n))))
    -- Need: (S₂.applyAExpr ae₁ |>.varClose 0 x).ctxCompat ((S₂.compose S₁).applyCtx Γ)
    -- First lift ae₁ through S₂
    have hα_ae₁ : ∀ α, α < n + 1 → α ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) → α ∉ ae₁.tyOf.freeVars := by
      intro α hlt hctx hmem
      rcases W_tyVarsBounded_weak hfV' hfO' hv₁ α hmem with h | h
      · omega
      · exact hctx h
    have hdr₁' : ∀ α, α < n + 1 → α ∉ Scheme.freeVarsCtx (Γ.addVar x (.mono (.var n))) →
        S₁.find? α = none ∧ α ∉ substFreeVars S₁ :=
      fun α hlt hctx => W_domRangeDisjoint hfV' hfO' hv₁ hlt hctx
    -- Lift ae₁ through S₂ (from unify ae₁.tyOf .bool)
    have l₁ : (S₂.applyAExpr ae₁).ctxCompat (S₂.applyCtx (S₁.applyCtx (Γ.addVar x (.mono (.var n))))) :=
      AExpr.ctxCompat_applyAExpr S₂ ae₁ (S₁.applyCtx (Γ.addVar x (.mono (.var n)))) _
        (freshness_applyCtx_vars S₁ _ _ _ (W_mono hv₁) hfV')
        (freshness_applyCtx_ops S₁ _ _ _ (W_mono hv₁) hfO')
        (fun x' σ hf α hα => by
          rw [Subst.applyCtx_vars_find?] at hf
          cases hv : (Γ.addVar x (.mono (.var n))).vars.find? x' with
          | none => simp [hv] at hf
          | some σ₀ =>
            simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
            exact unify_rangeDisjoint hS₂ α
              (hα_ae₁ α (hfV' x' σ₀ hv α hα) (hdV' x' σ₀ hv α hα))
              (by simp [Ty.bool, Ty.freeVars]))
        (fun f' σ hf α hα => by
          simp [Subst.applyCtx, Map.find?_fmap] at hf
          cases hv : (Γ.addVar x (.mono (.var n))).ops.find? f' with
          | none => simp [hv] at hf
          | some σ₀ =>
            simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
            exact unify_rangeDisjoint hS₂ α
              (hα_ae₁ α (hfO' f' σ₀ hv α hα) (hdO' f' σ₀ hv α hα))
              (by simp [Ty.bool, Ty.freeVars]))
        (fun x' σ hf α hα => by
          rw [Subst.applyCtx_vars_find?] at hf
          cases hv : (Γ.addVar x (.mono (.var n))).vars.find? x' with
          | none => simp [hv] at hf
          | some σ₀ =>
            simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
            exact unify_domDisjoint hS₂ α
              (hα_ae₁ α (hfV' x' σ₀ hv α hα) (hdV' x' σ₀ hv α hα))
              (by simp [Ty.bool, Ty.freeVars]))
        (fun f' σ hf α hα => by
          simp [Subst.applyCtx, Map.find?_fmap] at hf
          cases hv : (Γ.addVar x (.mono (.var n))).ops.find? f' with
          | none => simp [hv] at hf
          | some σ₀ =>
            simp [hv] at hf; subst hf; simp [Subst.applyScheme_vars] at hα
            exact unify_domDisjoint hS₂ α
              (hα_ae₁ α (hfO' f' σ₀ hv α hα) (hdO' f' σ₀ hv α hα))
              (by simp [Ty.bool, Ty.freeVars]))
        ih_result
    -- Compose S₂ ∘ S₁
    have l₂ : (S₂.applyAExpr ae₁).ctxCompat ((S₂.compose S₁).applyCtx (Γ.addVar x (.mono (.var n)))) :=
      ctxCompat_applyCtx_compose _ S₂ S₁ (Γ.addVar x (.mono (.var n)))
        (fun x' σ hf α hα => (hdr₁' α (hfV' x' σ hf α hα) (hdV' x' σ hf α hα)).1)
        (fun f' σ hf α hα => (hdr₁' α (hfO' f' σ hf α hα) (hdO' f' σ hf α hα)).1)
        (fun x' σ hf α hα => (hdr₁' α (hfV' x' σ hf α hα) (hdV' x' σ hf α hα)).2)
        (fun f' σ hf α hα => (hdr₁' α (hfO' f' σ hf α hα) (hdO' f' σ hf α hα)).2)
        l₁
    rw [Subst.applyCtx_addVar] at l₂
    exact AExpr.ctxCompat_varClose_addVar _ _ _ _ _ l₂
  | case9 => contradiction

---------------------------------------------------------------------
-- Main theorem (public)
---------------------------------------------------------------------

theorem W_ctxCompat
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
    (h : W Γ e n = .ok (S, ae, n')):
    ae.ctxCompat (S.applyCtx Γ) :=
  W_ctxCompat_aux hfreshVars hfreshOps
    (fun x σ hf α hα => fun hmem => Nat.not_le.mpr (hfreshVars x σ hf α hα) (hctxFreeVars α hmem))
    (fun f σ hf α hα => fun hmem => Nat.not_le.mpr (hfreshOps f σ hf α hα) (hctxFreeVars α hmem))
    h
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

theorem W_sound_alt
    (hfreshVars : ∀ x σ, Γ.vars.find? x = some σ → ∀ α ∈ σ.vars, α < n)
    (hfreshOps : ∀ f σ, Γ.ops.find? f = some σ → ∀ α ∈ σ.vars, α < n)
    (hctxFreeVars : ∀ α ∈ Scheme.freeVarsCtx Γ, n ≤ α)
    (h : W Γ e n = .ok (S, ae, n')):
    ae.erase = e ∧ HasType (S.applyCtx Γ) e (Scheme.mono ae.tyOf) := by
  have herase := W_erase h
  have htyA   := W_well_typed h
  have hcompat := W_ctxCompat hfreshVars hfreshOps hctxFreeVars h
  have hty    := HasTypeA_implies_HasType ae ae.tyOf (S.applyCtx Γ) htyA hcompat
  exact ⟨herase, herase ▸ hty⟩

end HM
