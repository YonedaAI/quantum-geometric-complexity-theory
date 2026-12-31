module

public import QGCT.Masking.TensorMenu

/-!
# One even order under an exact cap on the number of positions

When the allowed pools are very small, all tuples up to a suitable
order can be included. The count is still within the same bound
because in this regime the position deficit is already large.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {n t B D h C a : ℕ}

theorem direct_tensor_menu (hn : 0 < n) (ha : n ≤ a) (hB : n+2 ≤ B)
    (hc : n^2 ≤ C*a*digits n) (hd : 2^n ≤ B^(2*(D/2))) (hr : 2^n ≤ B^(2*(t/2))) :
    ∃ F : Family n, F.card ≤ 2^((2*C+5)*a) ∧
      (∀ U ∈ F, U.card ≤ D) ∧ TensorReconstructs B t F := by
  let k := min (min (D/2) (t/2)) (n/digits n+1)
  have hk : k ≤ min (D/2) (t/2) := min_le_left _ _
  have hh : 2^n ≤ B^(2*k) := by
    unfold k
    rcases min_choice (min (D/2) (t/2)) (n/digits n+1) with he|he
    · rw [he]
      rcases min_choice (D/2) (t/2) with he|he
      · rwa [he]
      rwa [he]
    rw [he]
    exact order_budget hn hB n
  have hp : 0 < k := by
    by_contra! he
    have hb := Nat.one_lt_two_pow hn.ne'
    rw [Nat.eq_zero_of_le_zero he,mul_zero,pow_zero] at hh
    omega
  obtain ⟨F,hf,hF,hb⟩ := universal_buckets (le_refl n) (2*k)
  refine ⟨F,hf.trans ?_,fun U hu => (hF U hu).trans ?_,?_⟩
  · apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2
      ((min_le_right _ _).trans (Nat.le_succ _)))).trans
      ((count_exponent ha hc).trans (Nat.mul_le_mul_right _ (by omega)))
  · simp only [Nat.sub_self,pow_zero,mul_one]
    exact (Nat.mul_le_mul_left 2 (hk.trans (min_le_left _ _))).trans (Nat.mul_div_le _ _)
  exact fun _ _ hm _ hg => full_majority (hm.covered hp (by omega) hb) hp (by omega) hh hg

theorem exact_tensor_menu (hn : 2 ≤ n) (ha : n ≤ a) (hB : n+2 ≤ B)
    (hc : h^2 ≤ C*a*digits n) (hd : 2^n ≤ B^(2*(2^(n-h)/2))) (hr : 2^n ≤ B^(2*(t/2))) :
    ∃ F : Family n, F.card ≤ 2^((4*C+21)*a) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h)) ∧ TensorReconstructs B t F := by
  have hp : 0 < n := by omega
  have ht : 2 ≤ t := by
    by_contra! he
    have hb := Nat.one_lt_two_pow hp.ne'
    rw [show t/2 = 0 by omega,mul_zero,pow_zero] at hr
    omega
  have he := inflated_deficit hp ha hc
  rw [show 4*C+21 = 2*(2*C+8)+5 by ring]
  rcases le_total (h+2*digits n) n with hw|hw
  · obtain ⟨F,hf,hF,hu⟩ := tensor_menu hp ha hw hB he ht hr
    exact ⟨F,hf,fun U hv => (hF U hv).trans (absorb_overhead hn hw),hu⟩
  exact direct_tensor_menu hp ha hB ((Nat.pow_le_pow_left hw 2).trans he) hd hr

end Positions

end QGCT.Masking
