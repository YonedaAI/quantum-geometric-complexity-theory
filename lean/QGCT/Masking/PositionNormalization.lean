module

public import QGCT.Masking.PositionUpper

/-!
# Exponential menu size and the cost of prefix classes

Let q be one plus the binary logarithm of n, rounded down. A position
deficit w with w² ≤ C·t·q permits a menu of size 2^((2C+5)t).
For the endpoint w = n a shorter direct tuple construction works
provided the maximum number of positions allows sufficient order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Conditioned

namespace Positions

variable {n w C t B D : ℕ}

def digits (n : ℕ) := Nat.log 2 n + 1

theorem digits_pos (n : ℕ) : 0 < digits n := Nat.succ_pos _

theorem order_budget (hn : 0 < n) (hB : n+2 ≤ B) (w : ℕ) :
    2^w ≤ B^(2*(w/digits n+1)) := by
  have hh : 2^(digits n) ≤ B^2 := by
    rw [digits,pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hn.ne')).trans
      (by nlinarith)
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_mul_div_succ w (digits_pos n)).le).trans
  rw [pow_mul,pow_mul B]
  exact Nat.pow_le_pow_left hh _

theorem count_exponent (hw : w ≤ t) (hc : w^2 ≤ C*t*digits n) :
    w*(2*(w/digits n+1+1)) ≤ (2*C+4)*t := by
  have hh : w*(w/digits n) ≤ C*t := by
    apply Nat.le_of_mul_le_mul_right _ (digits_pos n)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self w _)).trans (by rwa [← sq])
  nlinarith

theorem menu_count (hn : 0 < n) (ht : n ≤ t) (hw : w ≤ n)
    (hc : w^2 ≤ C*t*digits n) :
    (2^n+1)*2^n + 2^(w*(2*(w/digits n+1+1))) ≤ 2^((2*C+5)*t) := by
  have hh : (2^n+1)*2^n ≤ 2^((2*C+4)*t) := by
    have hl : 0 < 2^n := by positivity
    calc
      _ ≤ 2^(n+1)*2^n := Nat.mul_le_mul_right _ (by rw [pow_succ];omega)
      _ = 2^(n+1+n) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2)
    (count_exponent (hw.trans ht) hc)
  apply (Nat.add_le_add hh hu).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem normalized_menu (hn : 0 < n) (ht : n ≤ t) (hw : w ≤ n) (hB : n+2 ≤ B)
    (hc : w^2 ≤ C*t*digits n) :
    ∃ F : Family n, F.card ≤ 2^((2*C+5)*t) ∧
      (∀ U ∈ F, U.card ≤ (2*n+4)*2^(n-w)) ∧ Reconstructs B F := by
  obtain ⟨F,hf,hF,hr⟩ := universal_family hw (by omega : 0 < B)
    (Nat.succ_pos _) (order_budget hn hB w)
  refine ⟨F,hf.trans (menu_count hn ht hw hc),fun U hu => (hF U hu).trans ?_,hr⟩
  apply max_le
  · have hp : 0 < 2^(n-w) := by positivity
    nlinarith
  exact Nat.mul_le_mul_right _ (by have := Nat.div_le_self w (digits n); omega)

theorem tuple_reconstructs {F : Family n} {k : ℕ} (hB : 0 < B) (hr : 2^n ≤ B^(2*k))
    (hk : 0 < k) (hb : ∀ xs : Fin (2*k) → BitString n, ∃ U ∈ F, ∀ i, xs i ∈ U) :
    Reconstructs B F := by
  intro f g hp H hg
  have he : Equal f g univ univ (2*k) := by
    intro xs
    obtain ⟨U,hu,hx⟩ := hb xs
    exact (hp U hu).moment_eq _ hx
  exact he.majority (mem_univ _) univ_nonempty hB hk (by simpa [BitString]) hg

theorem direct_menu (hn : 0 < n) (ht : n ≤ t) (hB : n+2 ≤ B)
    (hc : n^2 ≤ C*t*digits n) (hr : 2^n ≤ B^(2*(D/2))) :
    ∃ F : Family n, F.card ≤ 2^((2*C+5)*t) ∧
      (∀ U ∈ F, U.card ≤ D) ∧ Reconstructs B F := by
  let k := min (D/2) (n/digits n+1)
  have hh : 2^n ≤ B^(2*k) := by
    unfold k
    rcases min_choice (D/2) (n/digits n+1) with he|he
    · rwa [he]
    rw [he]
    exact order_budget hn hB n
  have hk : 0 < k := by
    by_contra! he
    have hb := Nat.one_lt_two_pow hn.ne'
    rw [Nat.eq_zero_of_le_zero he,mul_zero,pow_zero] at hh
    omega
  obtain ⟨F,hf,hF,hb⟩ := universal_buckets (le_refl n) (2*k)
  refine ⟨F,hf.trans ?_,fun U hu => (hF U hu).trans ?_,tuple_reconstructs (by omega) hh hk hb⟩
  · apply Nat.pow_le_pow_right (by decide)
    exact (Nat.mul_le_mul_left n (Nat.mul_le_mul_left 2
      ((min_le_right _ _).trans (Nat.le_succ _)))).trans
      ((count_exponent ht hc).trans (Nat.mul_le_mul_right _ (by omega)))
  simp only [Nat.sub_self,pow_zero,mul_one]
  exact (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans (Nat.mul_div_le _ _)

end Positions

end QGCT.Masking
