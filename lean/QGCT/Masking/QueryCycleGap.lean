module

public import QGCT.Masking.QueryCycleEdits
public import QGCT.Masking.NoiseExponential

/-!
# The converse for exponential precision in powered measurements

Above the critical raw error rate, one nonconstructive pair of
families works at every order in a prescribed polynomial window.
The reference has polynomial size. The other family eventually
exceeds every polynomial in both gate cost and singleton price.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting QGCT.Batch Filter
open scoped Classical

namespace Coherent.Oscillation

variable {D : ℕ → ℕ} {c : ℕ} {w : ℝ}

theorem weight_poly (h : PolynomiallyBounded D) (c : ℕ) :
    PolynomiallyBounded (fun n => weight n (D n) c) := by
  have hh := (poly h).2
  unfold weight
  fun_prop

theorem gap (hd : PolynomiallyBounded D) (hw : 0 < w) (hc : (2:ℝ)^c < w^2) :
    ∃ f g : Tables, PolynomiallyBounded (fun n => size (g n)) ∧
      (∀ᶠ n in atTop, ∀ m ≤ D n, Cycles.Close (f n) (g n) (c+1) m (w^n)) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → ∀ᶠ n in atTop,
        (s n:ℝ) < maximumPrice {f n} ∧ s n < size (f n) := by
  have h₁ : 1 < Real.sqrt 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h₂ : (Real.sqrt 2)^c < w := by
    apply lt_of_pow_lt_pow_left₀ 2 hw.le
    rwa [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt (by norm_num)]
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min h₁ ((one_lt_div (by positivity)).mpr h₂))
  have hap : 0 < a := zero_lt_one.trans ha
  obtain ⟨hb,hb'⟩ := lt_min_iff.mp ha'
  let r (n : ℕ) := ⌊a^n⌋₊
  have hr (n) : (r n:ℝ) ≤ scale n 1 := by
    rw [scale,one_mul]
    exact (Nat.floor_le (by positivity : 0 ≤ a^n)).trans (pow_le_pow_left₀ hap.le hb.le _)
  choose f g hg hf he using fun n => lower (D n) c (hr n)
  refine ⟨f,g,(poly hd).1.mono_of_le hg,?_,fun s hs => ?_⟩
  · have hu : 1 < w / (a*(Real.sqrt 2)^c) :=
      (one_lt_div (by positivity)).mpr ((lt_div_iff₀ (by positivity)).mp hb')
    filter_upwards [Noise.growth_geometric (weight_poly hd c) hu] with n hn
    intro m hm xs
    apply (he n m hm xs).trans
    rw [div_pow,le_div_iff₀ (by positivity),mul_pow,← mul_assoc] at hn
    unfold scale
    rw [pow_mul]
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity : 0 ≤ a^n)) (by positivity)) (by positivity)
  have hp : PolynomiallyBounded (fun n => 289*(n+s n+1)^3+1) := by fun_prop
  filter_upwards [Noise.growth_geometric hp ha] with n hn
  have hu : (s n:ℝ) < maximumPrice {f n} := by
    by_contra! hx
    have hh : batchSize (f n) ≤ s n := Nat.ceil_le.mpr hx
    have hl : 289*(n+s n+1)^3+1 ≤ r n := Nat.le_floor hn
    have he' : classExponent n (batchSize (f n)) ≤ 289*(n+s n+1)^3 :=
      (classExponent_le ..).trans (by gcongr)
    exact (Nat.not_succ_le_self _) ((hl.trans (hf n)).trans he')
  exact ⟨hu,(Nat.cast_lt (α := ℝ)).mp (hu.trans_le (maximum_complexity _))⟩

end Coherent.Oscillation

end QGCT.Masking
