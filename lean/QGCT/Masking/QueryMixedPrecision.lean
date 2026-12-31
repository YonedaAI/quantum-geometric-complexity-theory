module

public import QGCT.Masking.QueryMixedBand

/-!
# One high-power estimate for all cycle counts

After normalization, the extra factors in a higher power each
cost at most one. No bound on the number of different cycle counts
is needed in the approximation argument.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Mixed

variable {n c j d D : ℕ} {f g : BooleanFunction n} {A b T x y : ℝ}

theorem estimate (hn : 0 ≤ A) (ht : 0 ≤ T) (hx : 2*|x| ≤ A*T) (hy : 2*|y| ≤ A*T)
    (he : |x-y| ≤ A) (q : ℕ) :
    |x^(q+1) - y^(q+1)| ≤ A^(q+1) * T^q := by
  have hp : (q+1:ℝ) ≤ (2:ℝ)^q := by
    exact_mod_cast Nat.lt_two_pow_self
  have h₁ : |x| ≤ A*T/2 := by linarith
  have h₂ : |y| ≤ A*T/2 := by linarith
  apply (Oscillation.power_difference h₁ h₂ q).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity :
    0 ≤ (A*T/2)^q)) he (abs_nonneg _) (by positivity)).trans
  rw [← mul_pow,show 2*(A*T/2) = A*T by ring,mul_pow,pow_succ]
  exact le_of_eq (by ring)

theorem power_bound (hb : 0 < b) (ht : 0 < T) (hn : 0 ≤ A) (ha : A ≤ T)
    (hw : A^(j+1)*b^n ≤ T^(j+2)) (hc : j < c)
    (hx : 2*|x| ≤ A*T) (hy : 2*|y| ≤ A*T) (he : |x-y| ≤ A) :
    |x^c-y^c| / (T^2)^c ≤ 1/b^n := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ q)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (estimate hn ht.le hx hy he (j+t)) (by positivity)).trans
  calc
    _ = (A^(j+1)*b^n) * A^t * T^(j+t) := by ring
    _ ≤ T^(j+2) * T^t * T^(j+t) := by gcongr
    _ = _ := by rw [Nat.succ_eq_add_one]; ring

theorem Band.approx (h : Band f g D A) (hd : d ≤ D) (hb : 0 < b)
    (hn : 0 ≤ A) (ha : A ≤ Oscillation.scale n 1)
    (hw : A^(j+1)*b^n ≤ Oscillation.scale n 1 ^ (j+2)) (hc : j < c)
    (xs : Fin d → BitString n) :
    |moment f xs ^ c - moment g xs ^ c| / (2^n)^c ≤ 1/b^n := by
  rcases h d hd xs with he|⟨he,hx,hy⟩
  · rw [he,sub_self,abs_zero,zero_div]
    positivity
  rw [← Oscillation.scale_one_sq]
  exact power_bound hb (Oscillation.scale_pos ..) hn ha hw hc hx hy he

end Coherent.Mixed

end QGCT.Masking
