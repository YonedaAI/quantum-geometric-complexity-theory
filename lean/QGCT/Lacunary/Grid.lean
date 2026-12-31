module

public import QGCT.Lacunary.Weights

/-!
# Factorial denominators for filtered increments
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

open QGCT.Spectral QGCT.Comparison QGCT.Torsion
namespace QGCT.Lacunary

theorem clears_frequency {n k : ℕ} (h : k < n) : Clears (scale n ^ 2) (frequency k) := by
  have hv : Clears (k+1) ((k:ℝ)/(↑k+1)) := by
    refine ⟨k,?_⟩
    push_cast
    rw [mul_comm,div_mul_cancel₀ _ (by positivity)]
  rw [← cast_point,pointQ]
  push_cast
  exact (hv.raise ((Nat.dvd_factorial (by omega) h).trans
    (dvd_mul_left n.factorial (2^n.factorial)))).pow _

theorem clears_test {n d k : ℕ} (hk : k < n) (hd : d ≤ n) :
    Clears (scale n ^ (2*d)) (multiplier d (frequency k)) := by
  unfold multiplier
  rw [pow_mul]
  simpa only [card_range] using Clears.prod (s := range d)
    (f := fun i => frequency k - frequency i) (fun i hi =>
      (clears_frequency hk).sub (clears_frequency ((mem_range.mp hi).trans_le hd)))

def step (k d : ℕ) := multiplier d (frequency k) / 2

theorem step_bounds (k d : ℕ) : step k d ∈ Set.Icc (0:ℝ) 1 := by
  unfold step
  have h := bounds k d
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem clears_step {n d k : ℕ} (hk : k < n) (hd : d ≤ n) :
    Clears (2 * scale n ^ (2*d)) (step k d) := by
  have hh : Clears 2 (1/2) := ⟨1,by norm_num⟩
  rw [step,div_eq_inv_mul]
  simpa only [one_div] using hh.mul (clears_test hk hd)

end QGCT.Lacunary
