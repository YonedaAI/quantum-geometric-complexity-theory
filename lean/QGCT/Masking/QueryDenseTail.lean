module

public import QGCT.Masking.QueryDenseWitness

/-!
# The same reference hides every larger power simultaneously

Once the nontrivial translated correlations are less than half
the number of shifts, a geometric estimate controls all higher
powers. No upper bound on their number or their size is imposed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise Filter
open scoped Classical

namespace Coherent.Dense

variable {n c d j m : ℕ} {x y a z L N : ℝ} {f g : BooleanFunction n}

theorem high_difference (hx : |x| ≤ L) (hy : |y| ≤ L) (hl : 2*L ≤ N) (hj : c ≤ j) :
    |x^(j+1) - y^(j+1)| ≤ (2*L)^c * |x-y| * N^(j-c) := by
  have hp := (abs_nonneg _).trans hx
  have hh : (j+1:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast Nat.lt_two_pow_self
  apply (Oscillation.power_difference hx hy j).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (pow_nonneg hp _)) (abs_nonneg _)).trans
  rw [← mul_pow,mul_right_comm _ |x-y| (N^(j-c))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl (j-c))
    (by positivity : (0:ℝ) ≤ (2*L)^c))
  rw [← pow_add,Nat.add_sub_of_le hj]

def factor (n d c : ℕ) := (2*(Oscillation.mass n d + 2*d))^c * (2*d)

theorem high_moments (hg : Oscillation.Good d g) (ha : 0 ≤ a)
    (he : (edits f g:ℝ) ≤ a^n) (hm : m ≤ d) (hj : c ≤ j)
    (hl : 2*(((Oscillation.mass n d:ℝ)+2*d)*base a^n) ≤ 2^n) :
    Cycles.Close f g (j+1) m (factor n d c * (rate a c)^n * (2^n)^(j-c)) := by
  intro xs
  have hb := base_pos a
  rcases correlations hg ha he hm xs with h|⟨hh,hp,hr⟩
  · rw [h,sub_self,abs_zero]
    unfold rate
    positivity
  have hu := amplitude_bound ha n d
  apply (high_difference (hh.trans hu) (hp.trans hu) hl hj).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ (2*(((Oscillation.mass n d:ℝ)+2*d)*base a^n))^c)).trans
  rw [factor,rate,mul_pow,mul_pow,mul_pow,swapped (base a) n c]
  push_cast
  simp only [mul_pow]
  exact le_of_eq (by ring)

variable {D : ℕ → ℕ}

theorem high_room (hd : PolynomiallyBounded D) (ha : 0 < a) (hl : a < 2) (hz : 0 < z)
    (he : rate a c * z < 2^(c+1)) :
    ∀ᶠ n in atTop, ∀ g : BooleanFunction n, Oscillation.Good (D n) g →
      ∀ j ≥ c+1, Quiet g ⌊a^n⌋₊ j (D n) z := by
  have hh := (Oscillation.poly hd).2
  have hm : PolynomiallyBounded (fun n => 2*(Oscillation.mass n (D n)+2*D n)) := by fun_prop
  have hf : PolynomiallyBounded (fun n => factor n (D n) c) := by unfold factor;fun_prop
  filter_upwards [growth hm (base_pos a) (base_lt hl),growth hf (rate_pos ha c)
    ((lt_div_iff₀ hz).mpr he)] with n hn ht
  intro g hg j hj f hu m hM xs
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  push_cast at hn
  rw [mul_assoc] at hn
  apply (high_moments hg ha.le ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)))
    hM (show c ≤ j by omega) hn xs).trans
  apply (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ (2^n)^(j-c))).trans_eq
  rw [swapped 2 n (j-c),← mul_pow,div_mul_eq_mul_div,← pow_add,show c+1+(j-c)=j+1 by omega]

end Coherent.Dense

end QGCT.Masking
