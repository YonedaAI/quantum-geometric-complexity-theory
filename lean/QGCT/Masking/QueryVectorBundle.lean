module

public import QGCT.Masking.QueryVectorComparison

/-!
# A single jointly indistinguishable family with quadratic shared overhead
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

variable {x y δ : ℝ}

/-- The same encoder works for the entire universe of square vector
functions on the hidden face, with no restriction on its payloads. -/
structure Bundle (m : ℕ) (x ε y δ : ℝ) (J : Encoder n j) : Prop where
  shared : Local m J.base
  cost : J.overhead ≤ 38*(n+1)^2
  pairwise : ∀ U V, Comparison 3 x ε y δ (J.write U) (J.write V)

theorem bundle [NeZero j] (hm : 4*j≤m) (hp : j+p≤m) (hn : (4+(l+1))*j+p≤n)
    (hu : n≤4*j+l*m+(j+p)) (hx : 0≤x) (he : x*(2:ℝ)^((4+(l+1))*j)/2^n ≤ ε)
    (hy : y/(2:ℝ)^p≤δ) :
    ∃ J : Encoder n j, Bundle m x ε y δ J := by
  rw [← add_assoc,Nat.succ_mul (4+l) j] at hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+p≤n by omega)
  rw [hk,add_comm (j+p) k] at hu hn he ⊢
  obtain ⟨J,hJ⟩ := sparse (l:=l) hm (by omega : (4+l)*j≤k) (by omega)
  have hl : l+1 ≤ k+(j+p) := by
    have h' := Nat.le_mul_of_pos_right (4+l) (NeZero.pos j)
    omega
  exact ⟨J.extend p,(hJ.extend hp).shared,(hJ.extend hp).overhead (by omega) hl,
    compare_guard hJ hp hx he hy⟩

theorem fill (hβ : 0<β) (hb : 0<b) (hr : b < (2:ℝ)^β) :
    ∀ᶠ n : ℕ in atTop, b^n ≤ 2^width β n := by
  filter_upwards [Dense.growth (show PolynomiallyBounded (fun _ => 2) by fun_prop) hb hr]
    with n hn
  have ht := (rate_bounds hβ 0 n).2
  simp only [rate,Nat.zero_add,pow_one] at ht
  norm_num at hn
  linarith only [ht,hn]

theorem allowance_width (hβ : 0<β) (hγ : 0<γ) (h : (k:ℝ)*γ+β ≤ α) (n : ℕ) :
    k*width γ n + width β n ≤ width α n := by
  apply Nat.le_floor
  push_cast
  have hh := mul_le_mul_of_nonneg_left (width_upper hγ n) (Nat.cast_nonneg (α:=ℝ) k)
  linarith only [hh,width_upper hβ n,mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

theorem charged_width (hb : 0<b) (hf : (v*b)^n ≤ (2:ℝ)^p)
    (hk : k+p≤n) : v^n*(2:ℝ)^k/2^n ≤ 1/b^n := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm,← mul_pow]
  apply (mul_le_mul_of_nonneg_right hf (by positivity : 0≤(2:ℝ)^k)).trans
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) hk

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
