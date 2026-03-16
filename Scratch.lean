import Strata.Experiment.HM.AlgorithmW
import Strata.Experiment.HM.Erasure
import Strata.Experiment.HM.WellTyped

namespace HM

private theorem mem_values_of_find {S : Subst} {k : Nat} {τ : Ty} (h : S.find? k = some τ) :
    τ ∈ S.values := by
  induction S with
  | nil => simp [Map.find?] at h
  | cons p rest ih =>
    simp [Map.find?] at h
    simp [Map.values]
    split at h
    · cases h; left; subst_vars; rfl
    · right; exact ih h

theorem apply_freeVars_ge (S : Subst) (t : Ty) (n : Nat)
    (ht : ∀ α ∈ t.freeVars, n ≤ α) (hS : ∀ α ∈ substFreeVars S, n ≤ α) :
    ∀ α ∈ (S.apply t).freeVars, n ≤ α := by
  induction t using Ty.ind' with
  | hvar k =>
    simp [Ty.freeVars] at ht
    simp [Subst.apply]
    cases hfind : S.find? k with
    | none => simp [Ty.freeVars]; exact ht
    | some τ =>
      intro α hα
      apply hS
      simp [substFreeVars]
      exact ⟨τ, mem_values_of_find hfind, hα⟩
  | hcon name args ih =>
    simp only [Subst.apply, Ty.freeVars] at *
    sorry
