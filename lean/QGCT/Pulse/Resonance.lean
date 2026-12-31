module

public import QGCT.Pulse.Quadratic

/-!
# Excluding all integer resonances by algebraic independence of the half-traces
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

variable {ι : Type*} [Fintype ι] {z x : ι → ℂ}

theorem erase_factor (hn : ∀ j, z j ≠ 0) (ht : ∀ j, z j + (z j)⁻¹ = 2*x j)
    {m : ι → ℤ} (hm : ∏ j, z j ^ m j = 1) (i : ι) :
    IsIntegral (Algebra.adjoin ℚ (x '' {i}ᶜ)) (z i ^ (-m i)) := by
  have he := (mul_prod_erase univ (fun j => z j ^ m j) (mem_univ i)).trans hm
  rw [zpow_neg,inv_eq_of_mul_eq_one_right he]
  apply IsIntegral.prod
  intro j hj
  refine powers (hn j) (ht j) ?_ (m j)
  exact Algebra.subset_adjoin ⟨j,(mem_erase.mp hj).1,rfl⟩

theorem no_resonance (hx : AlgebraicIndependent ℚ x)
    (hn : ∀ j, z j ≠ 0) (ht : ∀ j, z j + (z j)⁻¹ = 2*x j)
    {m : ι → ℤ} (hm : ∏ j, z j ^ m j = 1) : m = 0 := by
  have hm' : ∏ j, z j ^ (-m) j = 1 := by
    simp only [Pi.neg_apply,zpow_neg,prod_inv_distrib,hm,inv_one]
  ext i
  by_contra h
  have ht' := ((AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hx).2
  have hp := erase_factor hn ht hm' i
  rw [Pi.neg_apply,neg_neg] at hp
  exact ht' (dependent h hp (erase_factor hn ht hm i) (ht i))

open UnitAddTorus

def Aperiodic (u : UnitAddTorus ι) := ∀ m, mFourier m u = 1 → m = 0

theorem phase_criterion {u : UnitAddTorus ι}
    (ha : AlgebraicIndependent ℚ (fun j => ((u j).toCircle : ℂ).re)) : Aperiodic u := by
  let z := fun j => ((u j).toCircle : ℂ)
  have h := ha.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ)
    (show Function.Injective (algebraMap ℝ ℂ) from (algebraMap ℝ ℂ).injective)
  intro m hm
  refine no_resonance (z := z) h (fun j => Circle.coe_ne_zero _) (fun j => ?_) ?_
  · change z j + (z j)⁻¹ = 2 * ((z j).re : ℂ)
    rw [show (z j)⁻¹ = conj (z j) by rw [show z j = ((u j).toCircle : ℂ) from rfl,
      ← Circle.coe_inv,Circle.coe_inv_eq_conj],Complex.add_conj]
    push_cast
    rfl
  simpa only [mFourier,ContinuousMap.coe_mk,AddCircle.fourier_apply,AddCircle.toCircle_zsmul,
    Circle.coe_zpow,z] using hm

end QGCT.Pulse
