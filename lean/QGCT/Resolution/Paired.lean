module

public import QGCT.Resolution.Distance

/-!
# Uniform spectral spacing after adjoining all inverse phases
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def both (d : ℕ) (p : Bool × Fin (d+1)) :=
  if p.1 then (point p.2.val)⁻¹ else point p.2.val

variable {d K : ℕ}

theorem direct (hK : 8*5^(d+1) ≤ K) (i j : Fin (d+1)) (h : i ≠ j) :
    8 ≤ (K:ℝ) * ‖(point i.val:ℂ)-point j.val‖ := by
  rcases lt_or_gt_of_ne h with h|h
  · rw [norm_sub_rev,difference _ _ h]
    exact gap (by omega) (by omega) hK
  rw [difference _ _ h]
  exact gap (by omega) (by omega) hK

theorem separated (hK : 8*5^(d+1) ≤ K) (i j : Bool × Fin (d+1)) (h : i ≠ j) :
    8 ≤ (K:ℝ) * ‖(both d i:ℂ)-both d j‖ := by
  obtain ⟨a,i⟩ := i
  obtain ⟨b,j⟩ := j
  cases a <;> cases b <;> simp only [both,Bool.false_eq_true,↓reduceIte]
  · exact direct hK i j (fun he => h (Prod.ext rfl he))
  · rw [opposite]
    exact gap (by omega) (by omega) hK
  · rw [norm_sub_rev,opposite]
    exact gap (by omega) (by omega) hK
  rw [Circle.coe_inv_eq_conj,Circle.coe_inv_eq_conj,← map_sub,Complex.norm_conj]
  exact direct hK i j (fun he => h (Prod.ext rfl he))

theorem count_pairs [FiniteDimensional ℂ E] {A : Experiment E}
    (hK : 8*5^(d+1) ≤ K) (h : ∀ j ≤ d, Hits A K (point j)) :
    2*(d+1) ≤ finrank ℂ E := by
  have hh (p : Bool × Fin (d+1)) : Hits A K (both d p) := by
    have he := h p.2.val (Nat.le_of_lt_succ p.2.isLt)
    unfold both
    split <;> [exact he.inv; exact he]
  have hc := count (both d) (separated hK) hh
  rwa [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc

end QGCT.Resolution
