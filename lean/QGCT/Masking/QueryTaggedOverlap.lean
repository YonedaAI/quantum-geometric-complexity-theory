module

public import QGCT.Masking.QueryTaggedCounts

/-!
# Opposite labels force small overlap

The table defining the labels is arbitrary. Two opposite labels
certify that the concatenated tuple still has a nonempty parity after
pair cancellation, whichever table is used to form the query rows.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged

open Coherent.Dense (Tuples)
open Cycles (row row_sign)

variable {n c d k L m q : ℕ} {u v : BooleanFunction n} {a b : Tuples n c}

theorem opposite (h : marked u a ≠ marked u b) (hg : Oscillation.Good d v) (hd : 2*c ≤ d) :
    Dense.raw (row v c a) (row v c b) ^ 2 ≤ 2^n * (Oscillation.mass n d:ℝ) := by
  obtain ⟨S,hs,he⟩ := Recovery.cancel_pairs (Fin.append a b)
  have hh (g : BooleanFunction n) (x) :
      sign (row g c a x) * sign (row g c b x) = Oscillation.parity g S x := by
    have ht := he (fun i => sign (translates g i x)) (fun _ => Mixed.sign_sq _)
    rw [Fin.prod_univ_add] at ht
    simp only [Fin.append_left,Fin.append_right,← row_sign] at ht
    exact ht.trans (prod_congr rfl fun i _ => by rw [translates,shift_comm])
  have hp : S.Nonempty := by
    by_contra! ht
    have hl := hh u (origin n)
    rw [Oscillation.parity,ht,prod_empty] at hl
    change sign (marked u a) * sign (marked u b) = 1 at hl
    cases h₁ : marked u a <;> cases h₂ : marked u b <;>
      first | exact h (h₁.trans h₂.symm) | norm_num [h₁,h₂,sign] at hl
  rw [Dense.raw,sum_congr rfl (fun x _ => hh v x)]
  exact hg S hp (by omega)

theorem opposite_bias (h : marked u a ≠ marked u b) (hg : Oscillation.Good d v) (hd : 2*c ≤ d)
    (hL : 0 < L) (hs : L * Oscillation.mass n d ^ k ≤ (2^n)^k) :
    Dense.bias (row v c a) (row v c b) ^ (2*k) ≤ 1/(L:ℝ) := by
  have he : Dense.bias (row v c a) (row v c b) ^ 2 ≤ (Oscillation.mass n d:ℝ)/2^n := by
    rw [Dense.bias,div_pow]
    field_simp
    nlinarith only [opposite h hg hd]
  rw [pow_mul]
  apply (pow_le_pow_left₀ (by positivity) he k).trans
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast hs

def samples (n c m : ℕ) := 4*c*(8*c)^2*m*(2^n)^(c-1)

theorem samples_le (hc : 0 < c)
    (hr : 4*c*(8*c)^2*m*Oscillation.mass n d ^ c ≤ 2^n) :
    samples n c m * Oscillation.mass n d ^ c ≤ (2^n)^c := by
  rw [samples,mul_right_comm _ ((2^n)^(c-1)),show ((2:ℕ)^n)^c = 2^n*(2^n)^(c-1) by
    rw [← pow_succ', Nat.sub_add_cancel hc]]
  exact Nat.mul_le_mul_right _ hr

theorem samples_large (hc : 0 < c) {T : Finset (BitString n)} (ht : #T = 2*m) :
    2*(Fintype.card (pool T c):ℝ) ≤ (samples n c m:ℝ) * (1/(8*c:ℝ))^2 ∧
    2*(1/(8*c:ℝ))*Fintype.card (pool T c) ≤ (m:ℝ)*(2^n)^(c-1)/2 := by
  have hh : (Fintype.card (pool T c):ℝ) ≤ c*((2*m:ℝ)*(2^n)^(c-1)) := by
    rw [Fintype.card_coe]
    exact_mod_cast (pool_card T c).trans_eq (by rw [ht])
  rw [samples]
  push_cast
  constructor
  · field_simp
    nlinarith only [hh]
  field_simp
  nlinarith only [hh]

theorem enough (hc : 0 < c) (hm : 2^c ≤ m) :
    2*((2:ℝ)^(n+2))^c < 2^(n+2)*2^c*((m:ℝ)*(2^n)^(c-1)) := by
  have ht : (2:ℝ)^c ≤ m := by exact_mod_cast hm
  rw [pow_add,mul_pow,show ((2:ℝ)^n)^c = 2^n*(2^n)^(c-1) by rw [← pow_succ',Nat.sub_add_cancel hc],
    Dense.swapped 2 2 c]
  have hu := mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (2:ℝ)^n*2^c*(2^n)^(c-1))
  linarith only [hu,show 0 < (2:ℝ)^n * (2^c)^2 * (2^n)^(c-1) by positivity]

end Coherent.Tagged

end QGCT.Masking
