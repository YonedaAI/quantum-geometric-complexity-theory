module

public import QGCT.Marked.Jump
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.FiniteType

/-!
# Valuation centers in the complex numbers

Keep the original complex field, including its transcendental elements.
A valuation need only have the prescribed center on the chosen subring.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


theorem outside {x : ℂ} (hx : ¬ IsIntegral ℤ x) :
    ∃ V : ValuationSubring ℂ, 1 < V.valuation x := by
  have he : x ∉ (integralClosure ℤ ℂ).toSubring := hx
  obtain ⟨V,_,hv⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn he
  exact ⟨V,lt_of_not_ge (fun h => hv (V.mem_of_valuation_le_one x h))⟩

theorem center (R : Subring ℂ) (P : Ideal R) [P.IsPrime] :
    ∃ V : ValuationSubring ℂ, R ≤ V.toSubring ∧ ∀ y : R, V.valuation y < 1 ↔ y ∈ P := by
  let A := (LocalSubring.ofPrime R P).toSubring
  obtain ⟨V,hV⟩ := (LocalSubring.ofPrime R P).exists_le_valuationSubring
  obtain ⟨h,hf⟩ := LocalSubring.le_def.mp hV
  let f : A →+* V.toSubring := Subring.inclusion h
  let : IsLocalHom f := hf
  have hr : R ≤ V.toSubring := (LocalSubring.le_ofPrime R P).trans h
  refine ⟨V,hr,fun y => ?_⟩
  have he : V.valuation y = 1 ↔ y ∉ P := by
    exact (V.valuation_eq_one_iff (f (algebraMap R A y))).symm.trans
      ((isUnit_map_iff f _).trans (IsLocalization.AtPrime.isUnit_to_map_iff A P y))
  have hle := (V.valuation_le_one_iff _).mpr (hr y.property)
  exact (lt_iff_le_and_ne.trans (and_iff_right hle)).trans (not_congr he |>.trans not_not)

end QGCT.Marked
