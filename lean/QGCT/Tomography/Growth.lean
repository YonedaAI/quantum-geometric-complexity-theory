module

public import QGCT.Tomography.Branches

/-!
# Dimension increments for even and odd measurement windows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Tomography

open QGCT.Rotor Matrix
open scoped ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I : Type*} (A : Experiment E) (x : I → E) (L : ℕ) (b : Bool)

theorem branch_eq : branch A x L b = ball A x L ⊔ extra A x L b := by
  apply le_antisymm _ (sup_le (base_le_branch ..) (extra_le ..))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨c,i,w,hw⟩,rfl⟩
  cases c
  · exact Submodule.mem_sup_left (reached A x i w hw)
  exact one_step A x L b i hw

theorem children : ball A x (L+1) = branch A x L b ⊔ branch A x L (!b) := by
  apply le_antisymm _ (sup_le (branch_le ..) (branch_le ..))
  rw [← state_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,w,hw⟩,rfl⟩
  cases w with
  | nil => exact Submodule.mem_sup_left (base_le_branch A x L b (start_mem _ _ i L))
  | cons c w =>
    rw [List.length_cons] at hw
    have hl : w.length ≤ L := by omega
    by_cases h : c = b
    · subst c
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨(true,i,⟨w,hl⟩),rfl⟩)
    have he : c = !b := by cases c <;> cases b <;> simp_all
    subst c
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨(true,i,⟨w,hl⟩),rfl⟩)

theorem next_eq : ball A x (L+1) = branch A x L b ⊔ extra A x L (!b) := by
  rw [children A x L b,branch_eq A x L (!b),← sup_assoc,
    sup_eq_left.mpr (base_le_branch A x L b)]

theorem monotone_ball : ball A x L ≤ ball A x (L+1) :=
  (base_le_branch A x L true).trans (branch_le ..)

variable [Fintype I]

theorem plus_bound (U : Submodule ℂ E) [FiniteDimensional ℂ U] :
    finrank ℂ (U ⊔ extra A x L b : Submodule ℂ E) ≤ finrank ℂ U + Fintype.card I := by
  have he : finrank ℂ (extra A x L b) ≤ Fintype.card I :=
    (finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact Fintype.card_range_le _)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U (extra A x L b)
  omega

theorem branch_bound :
    finrank ℂ (branch A x L b) ≤ finrank ℂ (ball A x L) + Fintype.card I := by
  rw [branch_eq]
  exact plus_bound ..

theorem next_bound :
    finrank ℂ (ball A x (L+1)) ≤ finrank ℂ (branch A x L b) + Fintype.card I := by
  rw [next_eq A x L b]
  exact plus_bound ..

theorem branch_cap : finrank ℂ (branch A x L b) ≤ Fintype.card I * (2*L+2) := by
  have h := ball_bound A x L
  have g := branch_bound A x L b
  rw [show 2*L+2 = (2*L+1)+1 by omega,mul_add _ _ 1,mul_one]
  omega

end QGCT.Tomography
