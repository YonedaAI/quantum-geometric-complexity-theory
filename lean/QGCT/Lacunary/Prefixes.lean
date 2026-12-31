module

public import QGCT.Lacunary.Grid

/-!
# Speed and denominator bounds for a common sequence of prefixes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Filter Topology MvPolynomial

open QGCT.Spectral QGCT.Comparison QGCT.Torsion
namespace QGCT.Lacunary

variable (M : ℕ) (z : ℕ → ℕ)

def prefixValue (n d : ℕ) := ∑ j ∈ range n, base M j * step (z j) d

theorem moderate_prefix (hz : ∀ j, z j ≤ j) (d : ℕ) :
    Moderate scale (fun n => prefixValue M z n d) := by
  refine ⟨2,1+2*d,by decide,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hd
  apply Clears.sum
  intro j hj
  have h := (clears_base M n j (mem_range.mp hj)).raise (n := scale n)
    (dvd_mul_right ..)
  rw [pow_add,pow_one,mul_left_comm]
  exact h.mul (clears_step (lt_of_le_of_lt (hz j) (mem_range.mp hj)) hd)

theorem prefix_bound (n d : ℕ) : |prefixValue M z n d| ≤ 1 := by
  have hp (j) : 0 ≤ base M j * step (z j) d :=
    mul_nonneg (base_pos _ _).le (step_bounds _ _).1
  rw [prefixValue,abs_of_nonneg (sum_nonneg fun _ _ => hp _)]
  refine (sum_le_sum fun j _ =>
    (mul_le_of_le_one_right (base_pos _ _).le (step_bounds _ _).2).trans (base_le M j)).trans ?_
  exact sum_le_hasSum _ (fun i _ => (mass_pos _).le) normalized

def response (d : ℕ) := ∑' j, base M j * step (z j) d

theorem response_sum (d : ℕ) : HasSum (fun j => base M j * step (z j) d) (response M z d) :=
  (Summable.of_nonneg_of_le (fun j => mul_nonneg (base_pos M j).le (step_bounds _ _).1)
    (fun _ => mul_le_of_le_one_right (base_pos _ _).le (step_bounds _ _).2)
    (summable M)).hasSum

theorem fast_prefix (d : ℕ) : Fast speed (fun n => prefixValue M z n d) (response M z d) :=
  tail_fast M (response_sum M z d) (fun _ => mul_nonneg (base_pos _ _).le (step_bounds _ _).1)
    (fun _ => mul_le_of_le_one_right (base_pos _ _).le (step_bounds _ _).2)

end QGCT.Lacunary
