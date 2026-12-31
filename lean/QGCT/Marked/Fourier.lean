module

public import QGCT.Periodic.Weights

/-!
# Fourier coordinates of a finite cyclic clock

The same clock will serve every mixture. Only the state of the clock
depends on the observed sequence.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


abbrev Modes (n : ℕ) := ↥(Polynomial.nthRootsFinset n (1 : ℂ))

variable {n a b : ℕ}

theorem size (hn : 0 < n) : Fintype.card (Modes n) = n := by
  rw [Fintype.card_coe]
  exact (Complex.isPrimitiveRoot_exp n hn.ne').card_nthRootsFinset

theorem power (hn : 0 < n) (z : Modes n) : z.val ^ n = 1 :=
  (Polynomial.mem_nthRootsFinset hn _).mp z.property

theorem norm (hn : 0 < n) (z : Modes n) : ‖z.val‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (power hn z) hn.ne'

theorem backwards {z : ℂ} (hz : z ^ n = 1) (ha : a ≤ n) :
    z ^ (n-a) = z⁻¹ ^ a := by
  rw [inv_pow]
  exact (inv_eq_of_mul_eq_one_left (by rw [← pow_add,Nat.sub_add_cancel ha,hz])).symm

theorem orthogonal (ha : a < n) (hb : b < n) :
    (∑ z : Modes n, z.val⁻¹ ^ a * z.val ^ b) = if a = b then (n : ℂ) else 0 := by
  have hn : 0 < n := by omega
  have he (z : Modes n) : z.val⁻¹ ^ a * z.val ^ b = z.val ^ (n-a+b) := by
    rw [← backwards (power hn z) ha.le,pow_add]
  have hd : n ∣ n-a+b ↔ a = b := by
    constructor
    · intro h
      have e := Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)
      omega
    · rintro rfl
      rw [Nat.sub_add_cancel ha.le]
  simp_rw [he]
  rw [sum_coe_sort _ (fun z : ℂ => z ^ (n-a+b)),cycle_sum hn,block]
  simp [hd]

def fourier (n : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ a ∈ range n, c a * z⁻¹ ^ a

theorem inversion (c : ℕ → ℂ) (hb : b < n) :
    (∑ z : Modes n, fourier n c z.val * z.val ^ b) = c b * n := by
  unfold fourier
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  have h (a : ℕ) (ha : a ∈ range n) :
      (∑ z : Modes n, c a * (z.val⁻¹ ^ a * z.val ^ b)) =
        if a = b then c a * (n : ℂ) else 0 := by
    rw [← mul_sum,orthogonal (mem_range.mp ha) hb,mul_ite,mul_zero]
  rw [sum_congr rfl h]
  simp [hb]

end QGCT.Marked
