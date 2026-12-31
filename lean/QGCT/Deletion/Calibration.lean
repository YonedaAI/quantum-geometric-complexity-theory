module

public import QGCT.Deletion.Empty

/-!
# Error in the observed failure rate is uniformly exponentially small
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

variable {P Q U : Word → Prop}

theorem density_or (P Q : Word → Prop) (n : ℕ) :
    density (fun x => P x ∨ Q x) n ≤ density P n + density Q n := by
  unfold density
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add,Nat.cast_le]
  simp only [Fintype.card_subtype]
  rw [Finset.filter_or]
  exact Finset.card_union_le _ _

theorem discrepancy (h : ∀ x, ¬U x → (P x ↔ Q x)) (n : ℕ) :
    |density P n - density Q n| ≤ density U n := by
  have hu (P Q : Word → Prop) (hh : ∀ x, ¬U x → (P x ↔ Q x)) :
      density P n - density Q n ≤ density U n := by
    rw [sub_le_iff_le_add]
    have he : ∀ x, P x → U x ∨ Q x := by
      intro x hx
      exact or_iff_not_imp_left.mpr fun hm => (hh x hm).mp hx
    exact (density_mono he n).trans (density_or _ _ n)
  exact abs_sub_le_iff.mpr ⟨hu _ _ h,hu _ _ (fun x hx => (h x hx).symm)⟩

theorem calibration (F : Set Word) (n : ℕ) :
    |density (Guarded F) n - density (fun x => ¬Right F x) n| ≤ (7/8:ℝ)^(n/3) := by
  exact (discrepancy (U:=fun x => ¬EmptyClause x)
    (fun _ hx => empty_right (not_not.mp hx)) n).trans (rarely_clear n)

theorem cheap_pass (n : ℕ) : density (Guarded ∅) n ≤ (7/8:ℝ)^(n/3) := by
  apply le_trans _ (rarely_clear n)
  apply density_mono
  intro x hx h
  simp [Guarded,h] at hx
end QGCT.Deletion
