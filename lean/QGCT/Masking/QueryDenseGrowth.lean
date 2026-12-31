module

public import QGCT.Masking.QueryDenseRates

/-!
# Geometric absorption for a fixed coherent experiment

A single constant query count handles an arbitrary polynomial bound
on the order of the powered moments observed at each width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter
open scoped Classical

namespace Coherent.Dense

variable {D : ℕ → ℕ} {a b z : ℝ} {c t : ℕ}

theorem growth (hd : PolynomiallyBounded D) (ha : 0 < a) (hb : a < b) :
    ∀ᶠ n in atTop, D n * a^n ≤ b^n := by
  filter_upwards [Noise.growth_geometric hd ((one_lt_div ha).mpr hb)] with n hn
  rwa [div_pow,le_div_iff₀ (by positivity)] at hn

theorem radius (ha : 0 < a) (hl : a < 2) (c : ℕ) :
    ∀ᶠ n in atTop, 2*(c:ℝ)*a^n ≤ 2^n := by
  simpa using growth (D := fun _ => 2*c) (by fun_prop) ha hl

theorem advantage (ha : 1 < a) (hb : 0 < b) (he : 2 < a*b) :
    ∀ᶠ n in atTop, 1/b^n < (⌊a^n⌋₊:ℝ)/(2*2^n) := by
  filter_upwards [growth (D := fun _ => 4) (by fun_prop) (by norm_num : (0:ℝ) < 2) he,
    Noise.growth_geometric (p := fun _ => 2) (by fun_prop) ha] with n hn ht
  have hp := Nat.lt_floor_add_one (a^n)
  rw [mul_pow] at hn
  norm_num at hn ht
  have hh : a^n < 2*(⌊a^n⌋₊:ℝ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [hn,mul_lt_mul_of_pos_right hh (by positivity : 0 < b^n)]

theorem swapped (x : ℝ) (n t : ℕ) : (x^n)^t = (x^t)^n := by
  rw [← pow_mul,mul_comm,pow_mul]

theorem frame_room (hd : PolynomiallyBounded D) (ha : 0 < a)
    (ht : 2^c * (base a)^t < 2^t) :
    ∀ᶠ n in atTop, ((2:ℝ)^n)^c * (amplitude n (D n) (a^n)/2^n)^t ≤ 1 := by
  let M := fun n => Oscillation.mass n (D n) + 2*D n
  have hm : PolynomiallyBounded (fun n => M n ^ t) := by
    have hh := (Oscillation.poly hd).2
    unfold M
    fun_prop
  have hp := base_pos a
  filter_upwards [growth hm (by positivity) ht] with n hn
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (amplitude_nonneg n (D n) (pow_nonneg ha.le n)) (amplitude_bound ha.le n (D n)) t)
    (by positivity : (0:ℝ) ≤ (2^n)^c)).trans
  rw [mul_pow,swapped _ n c,swapped (base a),swapped 2 n t]
  unfold M at hn
  rw [mul_pow] at hn
  push_cast at hn
  exact le_trans (le_of_eq (by ring)) hn

theorem moments_room (hd : PolynomiallyBounded D) (ha : 0 < a) (hz : 0 < z)
    (he : rate a c * z < 2^(c+1)) :
    ∀ᶠ n in atTop, ∀ g : BooleanFunction n, Oscillation.Good (D n) g →
      ∀ f, (Noise.edits f g:ℝ) ≤ a^n → ∀ m ≤ D n,
        Cycles.Close f g (c+1) m ((2^(c+1)/z)^n) := by
  filter_upwards [growth (Oscillation.weight_poly hd c) (rate_pos ha c)
    ((lt_div_iff₀ hz).mpr he)] with n hn
  exact fun _ hg _ hf _ hm xs => (moment_bound hg ha.le hf hm c xs).trans hn

end Coherent.Dense

end QGCT.Masking
