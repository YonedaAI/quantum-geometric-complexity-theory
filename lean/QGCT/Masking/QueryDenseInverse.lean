module

public import QGCT.Masking.QueryDenseSeparation

/-!
# An explicit constant query count at the inverse table-size scale

At tolerance 1/N with c ≥ 2 factors, 2c+1 queries suffice. The
additional ordinary moments can have arbitrary polynomial order.
The branching lower bound can approach (c−1)n/2 bits.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Dense

variable {a z : ℝ} {c : ℕ} {D : ℕ → ℕ}

theorem exact_queries (ha : a ≤ Real.sqrt 2) (c : ℕ) :
    2^c * base a ^ (2*c+1) < 2^(2*c+1) := by
  have hl : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  rw [base,max_eq_left ha,pow_succ,pow_mul,Real.sq_sqrt (by norm_num),← mul_assoc,← pow_add,
    ← two_mul,pow_succ]
  exact mul_lt_mul_of_pos_left hl (by positivity)

theorem inverse (hc : 2 ≤ c) (hz : 2 < z) (he : z^2 < 2^(c+1)) :
    ∃ a : ℝ, 1 < a ∧ a < Real.sqrt 2 ∧
      ∀ D, PolynomiallyBounded D → ∃ g, Profile g D c (2*c+1) a 2 z := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  have hl : (Real.sqrt 2)^c * z < 2^(c+1) := by
    simpa only [show max 1 (2/(z:ℝ)) = 1 from max_eq_left
        ((div_le_iff₀ (by linarith)).mpr (by linarith)),rate,base,max_eq_left root_gt.le,one_mul]
      using margin (by omega : 0 < c) (by linarith : 1 < z) he
  have hp : 0 < z := by linarith
  obtain ⟨a,ha,hh⟩ := exists_between (lt_min root_gt ((one_lt_div (by positivity)).mpr hl))
  obtain ⟨hr,ht⟩ := lt_min_iff.mp hh
  have hm : rate a c * z < 2^(c+1) := by
    rw [rate,base,max_eq_left hr.le,mul_assoc]
    exact (lt_div_iff₀ (by positivity)).mp ht
  refine ⟨a,ha,hr,fun _ hd => profile ha ?_ (by norm_num) hp (by linarith)
    hm (Nat.succ_pos _) (exact_queries hr.le _) hd⟩
  exact hr.trans (by rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num)

theorem five (hd : PolynomiallyBounded D) :
    ∃ g, Profile g D 2 5 (9/8) 2 (5/2) := by
  have hl : 9/8 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  apply profile (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) _ (by decide) (exact_queries hl 2) hd
  rw [rate,base,max_eq_left hl,pow_one]
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem five_spheres (hd : PolynomiallyBounded D) :
    ∃ g : Tables, PolynomiallyBounded (fun n => size (g n)) ∧
      ∀ᶠ n in atTop, Sphere (g n) ⌊(9/8:ℝ)^n⌋₊ 2 5 (D n) 2 (5/2) (21/20) := by
  obtain ⟨g,hg⟩ := five hd
  exact ⟨g,hg.easy,hg.spheres (by norm_num) (by norm_num) (by norm_num)⟩

end Coherent.Dense

end QGCT.Masking
