module

public import QGCT.Masking.QueryQuotientBounds

/-!
# The precision scale for a fixed fraction of linear coordinates

For a quotient of dimension floor(α n), raising a moment to power c
requires squared precision base at least 2^(α(c+1)). The additional
ambient requirement b≥2 is independent of the quotient dimension.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}

open QGCT.Voting

variable {P S : ℕ → ℕ} {U : ℕ → Set ℕ} {L : Tests N}

variable {α b : ℝ}

def width (α : ℝ) (n : ℕ) := ⌊α*n⌋₊

theorem within (ha : α ≤ 1) (j : ℕ) : width α j ≤ j := by
  apply Nat.floor_le_of_le
  simpa using mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)

theorem linear_width (ha : α ≤ 1) : LinearWidth (width α) :=
  ⟨1,by decide,Eventually.of_forall fun j => by simpa using within ha j⟩

theorem wide (ha : 0 < α) : Wide (width α) := by
  obtain ⟨A,hA⟩ := exists_nat_gt (2/α)
  have ht := (div_lt_iff₀ ha).mp hA
  have hp : (0:ℝ) < A := lt_trans (by positivity) hA
  refine ⟨A,by exact_mod_cast hp,?_⟩
  filter_upwards [eventually_ge_atTop A] with j hj
  have hu : 2 < α*j := by
    have h := ht.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) ha.le)
    rwa [mul_comm] at h
  have hf : α*j < (width α j:ℝ)+1 := Nat.lt_floor_add_one _
  have hv : α*j ≤ 2*(width α j:ℝ) := by linarith
  have he : (j:ℝ) ≤ width α j*(A:ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    nlinarith only [hv,mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg (α := ℝ) (width α j))]
  exact_mod_cast he

def rate (α : ℝ) (c : ℕ) := ((2:ℝ)^α)^(c+1)

theorem rate_bounds (ha : 0 < α) (c n : ℕ) :
    ((2:ℝ)^width α n)^(c+1) ≤ rate α c ^ n ∧
    rate α c ^ n ≤ ((2:ℝ)^width α n)^(c+1) * 2^(c+1) := by
  unfold rate
  rw [← pow_mul ((2:ℝ)^α),mul_comm (c+1),pow_mul ((2:ℝ)^α),← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  constructor
  · apply pow_le_pow_left₀ (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← pow_succ,← Real.rpow_natCast,Nat.cast_succ]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one _).le

theorem quotient_rate (h : Keeps (width α) id r (observation id U c b))
    (hc : 0 < c) (ha : 0 < α) (hl : α ≤ 1) (hb : 0 < b)
    (hu : Cycles.Envelope U) : rate α c ≤ b^2 := by
  obtain ⟨_,D,hD,hd⟩ := necessary h hc (by fun_prop) (wide ha) (within hl) hu
    (Eventually.of_forall fun _ => by positivity)
  by_contra! hh
  obtain ⟨j,hj,hw⟩ := (hd.and (Noise.growth_geometric (show
    PolynomiallyBounded (fun j => D j * 2^(c+1)) by fun_prop)
    ((one_lt_div (by positivity : (0:ℝ) < b^2)).mpr hh))).exists
  push_cast at hw
  rw [div_pow,← pow_mul b,mul_comm 2 j,pow_mul b] at hw
  rw [id_eq,one_div,inv_pow] at hj
  have hy := mul_lt_mul_of_pos_right hj.2 (by positivity : (0:ℝ)<2^(c+1))
  rw [inv_mul_eq_div,div_mul_eq_mul_div] at hy
  exact hy.not_ge (hw.trans (div_le_div_of_nonneg_right (rate_bounds ha c j).2 (by positivity)))

end Coherent.Quotients

end QGCT.Masking
