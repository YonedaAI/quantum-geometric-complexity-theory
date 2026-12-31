module

public import QGCT.Masking.QueryVectorStableRounding

/-!
# Uniform exact rounding for exponentially many copies and context ranks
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
namespace Fiber

variable {a c z d D m r : ℕ}

theorem square_margin (p : ℝ) (hp : 0≤p) (hu : p<1) :
    ∃ b : ℝ, 1<b ∧ b^2*p<1 := by
  let b := 1+(1-p)/4
  have he : b^2 ≤ 1+3*(1-p)/4 := by
    unfold b
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hu.le)]
  refine ⟨b,by unfold b;linarith,?_⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he hp)
  nlinarith

theorem rounding_window (p : ℝ) (hp : 0≤p) (hu : p<1) :
    ∃ b : ℝ, 1<b ∧ ∃ d₀ : ℕ, ∀ d m z a c : ℕ, d₀≤d → z≤2^m →
      shortfall (2^(m+1)) z ^ 2 ≤ p^d → 0<c → (a:ℝ)*c≤b^d →
      Nat.clog 2 (z^a*c) = m*a + Nat.clog 2 c := by
  obtain ⟨b,hb,he⟩ := square_margin p hp hu
  obtain ⟨d₀,hd₀⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/4 by norm_num) he
  refine ⟨b,hb,d₀,fun d m z a c hd hz ht hc h => stable_clog hz hc ?_⟩
  have hw := (pow_le_pow_of_le_one (by positivity : 0≤b^2*p) he.le hd).trans_lt hd₀
  rw [mul_pow,pow_right_comm] at hw
  have hh := mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) ht (by positivity) (by positivity)
  have hs := hh.trans_lt hw
  nlinarith

theorem stable_price_window (n r : ℕ) (hn : 0<n) :
    ∃ b : ℝ, 1<b ∧ ∃ d₀ : ℕ, ∀ d k z a c : ℕ, k+d₀≤d → 0<d →
      2*z ≤ (2^n)^d → shortfall ((2^n)^d) z ^ 2 ≤ remainder n (r+1)^(d-k) →
      0<c → (a:ℝ)*c≤b^(d-k) → Nat.clog 2 (z^a*c) = (n*d-1)*a + Nat.clog 2 c := by
  obtain ⟨b,hb,d₀,hh⟩ := rounding_window _ (remainder_nonneg n (r+1)) (remainder_lt ..)
  refine ⟨b,hb,d₀,fun d k z a c hd ht hz hu hc ha => ?_⟩
  have he : (2^n)^d = 2^(n*d-1+1) := by rw [Nat.sub_add_cancel (Nat.mul_pos hn ht),pow_mul]
  rw [he] at hz hu
  rw [pow_succ'] at hz
  exact hh (d-k) (n*d-1) z a c (by omega) (Nat.le_of_mul_le_mul_left hz (by decide)) hu hc ha

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
