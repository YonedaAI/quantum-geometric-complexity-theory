module

public import QGCT.Masking.QueryVectorPanelFraction

/-!
# Rounding a near optimum with an arbitrary integer prefactor
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

variable {a c z r : ℕ}

/-- Sufficient slack before crossing the next lower power of two. -/
def Fits (d a c : ℕ) (ε : ℝ) :=
  ε ≤ 1 ∧ (2:ℝ)^(Nat.clog 2 (d^a*c)) < 2*(d:ℝ)^a*c*(1-a*ε)

theorem fits_of_small (hd : 0<d) (hc : 0<c) (he : ε≤1)
    (h : 2*(d:ℝ)^a*c*a*ε < 1) : Fits d a c ε := by
  refine ⟨he,?_⟩
  have ht : (2:ℝ)^Nat.clog 2 (d^a*c)+1 ≤ 2*d^a*c := by
    rw [mul_assoc]
    exact_mod_cast clog_tight (show 0<d^a*c by positivity)
  linarith only [ht,h]

theorem fits_of_dyadic (h : d^a*c=2^r) (he : ε≤1) (hl : 2*(a:ℝ)*ε < 1) :
    Fits d a c ε := by
  refine ⟨he,?_⟩
  have hr : (d:ℝ)^a*c=2^r := by exact_mod_cast h
  rw [h,Nat.clog_pow _ _ (by decide),mul_assoc (2:ℝ) _ (c:ℝ),hr]
  linarith only [mul_lt_mul_of_pos_left hl (show 0<(2:ℝ)^r by positivity)]

theorem Fits.grid (hg : Fits d a c ε) (hl : (1-ε)*(d*(2:ℝ)^m) ≤ z)
    (hu : z ≤ d*2^m) :
    Nat.clog 2 (z^a*c) = m*a + Nat.clog 2 (d^a*c) := by
  apply clog_interval
  · rw [pow_add,pow_mul]
    apply le_trans (Nat.mul_le_mul_right c (Nat.pow_le_pow_left hu a))
    rw [mul_comm d,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
  have hp : 0 ≤ 1-ε := sub_nonneg.mpr hg.1
  have h₁ := pow_le_pow_left₀ (mul_nonneg hp (by positivity)) hl a
  rw [mul_pow,mul_pow] at h₁
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ -ε by linarith only [hg.1]) a
  rw [← sub_eq_add_neg,mul_neg,← sub_eq_add_neg] at hb
  have h₂ := hg.2.trans_le
    (mul_le_mul_of_nonneg_left hb (show 0≤2*(d:ℝ)^a*c by positivity))
  have hh := mul_lt_mul_of_pos_left h₂ (show 0<((2:ℝ)^m)^a by positivity)
  have ht : (2:ℝ)^(m*a+Nat.clog 2 (d^a*c)) < 2*((z:ℝ)^a*c) := by
    rw [pow_add,pow_mul]
    linarith only [hh,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) c)]
  exact_mod_cast ht


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
