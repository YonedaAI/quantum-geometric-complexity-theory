module

public import QGCT.Control.Threshold
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Uniform costs and the exact least reflection count
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open Real

variable {t : ℝ} {k : ℕ}

theorem chord (ht : 0 ≤ t) (hu : t ≤ 1/2) : arcsin t ≤ π/3 * t := by
  have hi : π/6 ∈ Set.Icc (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 (Set.left_mem_Icc.mpr pi_pos.le)
    hi (show 0 ≤ 1 - 2*t by linarith) (show 0 ≤ 2*t by linarith) (by ring)
  simp only [smul_eq_mul,sin_zero,sin_pi_div_six,mul_zero,zero_add] at hs
  rw [show 2*t*(1/2) = t by ring,show 2*t*(π/6) = π/3*t by ring] at hs
  have hp := mul_nonneg (by linarith [pi_pos] : 0 ≤ π/3) ht
  have hh := arcsin_le_arcsin hs
  rwa [arcsin_sin (by linarith [pi_pos]) (by nlinarith [pi_pos])] at hh

theorem necessary (ht : 0 ≤ t) (hu : t ≤ 1/2) (h : Achieves t k) :
    1 ≤ k * (2*t) := by
  have hh := ((price ht hu k).mp h).trans
    (mul_le_mul_of_nonneg_left (chord ht hu) (Nat.cast_nonneg k))
  apply (mul_le_mul_iff_of_pos_left pi_pos).mp
  linarith

theorem sufficient (ht : 0 ≤ t) (hu : t ≤ 1/2) (h : π/6 ≤ k*t) : Achieves t k := by
  have hs := sin_le (arcsin_nonneg.mpr ht)
  rw [sin_arcsin (by linarith) (by linarith)] at hs
  exact (price ht hu k).mpr (h.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)))

def cost (t : ℝ) : ℕ := ⌈π / 6 / arcsin t⌉₊

theorem priced (ht : 0 < t) (hu : t ≤ 1/2) (k : ℕ) :
    Achieves t k ↔ cost t ≤ k := by
  rw [price ht.le hu,cost,Nat.ceil_le,div_le_iff₀ (arcsin_pos.mpr ht)]

theorem minimal (ht : 0 < t) (hu : t ≤ 1/2) :
    IsLeast {k | Achieves t k} (cost t) :=
  ⟨(priced ht hu _).mpr le_rfl,fun _ hk => (priced ht hu _).mp hk⟩

end QGCT.Control
