module

public import QGCT.Control.Earliest

/-!
# Quantitative spacing of the squared comparison grid
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open QGCT.Comparison

variable {s : Bool} {i j d : ℕ}

theorem spaced (h : i < d) : (1/2:ℝ)^(2*d) ≤ weight d - weight i := by
  have hh : (d:ℝ)+1 ≤ (2:ℝ)^d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
  have hi : (i:ℝ)+1 ≤ d := by exact_mod_cast h
  have hp : (i:ℝ)+1 ≤ 2^d := by linarith
  have hy : ((i:ℝ)+1)*(d+1) ≤ (2:ℝ)^(2*d) := by
    rw [two_mul,pow_add]
    exact mul_le_mul hp hh (by positivity) (by positivity)
  have hz : 1 ≤ (d:ℝ)-i := by linarith
  rw [div_pow,one_pow,weight_eq,weight_eq,
    show (d:ℝ)/(d+1)-i/(i+1) = (d-i)/((i+1)*(d+1)) by field_simp; ring]
  gcongr

theorem separation (h : i < d) : (1/2:ℝ)^(4*d) ≤ frequency d - frequency i := by
  have hs := spaced h
  rw [show 4*d=2*d+2*d by omega,pow_add,frequency,frequency,sq_sub_sq,mul_comm (_ + _) (_ - _)]
  exact mul_le_mul hs (hs.trans (by linarith [weight_nonneg i])) (by positivity)
    (sub_nonneg.mpr (weight_mono h.le))

theorem depth_bound (d : ℕ) : (1/2:ℝ)^(4*d*d) ≤ base d := by
  rw [pow_mul]
  unfold base multiplier
  simpa only [prod_const,card_range] using prod_le_prod₀ (s := range d)
    (f := fun _ => (1/2:ℝ)^(4*d)) (g := fun i => frequency d - frequency i)
    (fun _ _ => by positivity) (fun _ h => separation (mem_range.mp h))

theorem First.gap (h : First s i d j) : (1/2:ℝ)^j ≤ base d :=
  (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (quadratic h.heard)).trans (depth_bound d)

end QGCT.Control
