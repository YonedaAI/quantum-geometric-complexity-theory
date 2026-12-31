module

public import QGCT.Masking.PositionNormalization

/-!
# A finite menu meeting the exact position cap

Increase the internal deficit by twice the number of bits of n to
absorb the linear overhead in the pool sizes. If the increased deficit
exceeds n, use the direct construction. Both cases obey the same count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions

variable {n h C t B : ℕ}

theorem inflated_deficit (hn : 0 < n) (ht : n ≤ t) (hc : h^2 ≤ C*t*digits n) :
    (h+2*digits n)^2 ≤ (2*C+8)*t*digits n := by
  have hd : digits n ≤ n := Nat.log_lt_self _ hn.ne'
  have he : (h+2*digits n)^2 ≤ 2*h^2+8*(digits n)^2 := by
    zify
    nlinarith [sq_nonneg ((h:ℤ)-2*digits n)]
  have hq := Nat.mul_le_mul_right (digits n) (hd.trans ht)
  nlinarith

theorem absorb_overhead (hn : 2 ≤ n) (hw : h+2*digits n ≤ n) :
    (2*n+4)*2^(n-(h+2*digits n)) ≤ 2^(n-h) := by
  have hh : 2*n+4 ≤ 2^(2*digits n) := by
    rw [Nat.mul_comm 2 (digits n),pow_mul]
    have he : n+1 ≤ 2^(digits n) := Nat.lt_pow_succ_log_self (by decide) _
    exact (show 2*n+4 ≤ (n+1)^2 by nlinarith).trans (Nat.pow_le_pow_left he _)
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [← pow_add,show 2*digits n + (n-(h+2*digits n)) = n-h by omega]

theorem exact_menu (hn : 2 ≤ n) (ht : n ≤ t) (hB : n+2 ≤ B)
    (hc : h^2 ≤ C*t*digits n) (hr : 2^n ≤ B^(2*(2^(n-h)/2))) :
    ∃ F : Family n, F.card ≤ 2^((4*C+21)*t) ∧
      (∀ U ∈ F, U.card ≤ 2^(n-h)) ∧ Reconstructs B F := by
  have hp : 0 < n := by omega
  have he := inflated_deficit hp ht hc
  rw [show 4*C+21 = 2*(2*C+8)+5 by ring]
  rcases le_total (h+2*digits n) n with hw|hw
  · obtain ⟨F,hf,hF,ha⟩ := normalized_menu hp ht hw hB he
    exact ⟨F,hf,fun U hu => (hF U hu).trans (absorb_overhead hn hw),ha⟩
  exact direct_menu hp ht hB ((Nat.pow_le_pow_left hw 2).trans he) hr

end Positions

end QGCT.Masking
