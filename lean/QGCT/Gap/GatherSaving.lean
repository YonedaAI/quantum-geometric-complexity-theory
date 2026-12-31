module

public import QGCT.Gap.GatherOdd
public import QGCT.Gap.DualFinite

/-!
# An entire interval attaining the integral saving bound

At every positive batch size up to 2q+1 inclusive the same
singleton attains the sharp finite-batch inequality. Its ordinary
cost is fixed already by the two-copy execution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k m N : ℕ}

theorem one_exact (hq : 0 < q) (hk : 32*q = 2^k) : profileCost 2 {target q} = k+3 := by
  have hh := batch (by decide : 0 < 1) hq (by omega : 32*q-1 < 2^k)
  have hl := two_row_integral {target q} (by decide : 0 < 2)
  have hu := one_lower hk
  rw [mul_one] at hh
  omega

theorem even_exact (hm : 0 < m) (hq : m ≤ q) (hk : 32*q = 2^k) :
    invariantCost 2 {target q} (2*m) = m*(2*(1+k)+1)+1 := by
  have hh := batch hm hq (by omega : 32*q-1 < 2^k)
  have hl := two_row_integral {target q} (by omega : 0 < 2*m)
  rw [one_exact (hm.trans_le hq) hk] at hl
  ring_nf at hh hl ⊢
  omega

theorem odd_exact (hq : 0 < q) (hm : m ≤ q) (hk : 32*q = 2^k) :
    invariantCost 2 {target q} (2*m+1) = m*(2*(1+k)+1)+(k+3) := by
  by_cases he : m = 0
  · simp [he,invariant_one,one_exact hq hk]
  have hh := odd_batch (by omega) hm hk
  have hl := two_row_integral {target q} (by omega : 0 < 2*m+1)
  rw [one_exact hq hk] at hl
  ring_nf at hh hl ⊢
  omega

theorem exact_batch (hq : 0 < q) (hk : 32*q = 2^k) (hn : 0 < N) (hb : N ≤ 2*q+1) :
    N * profileCost 2 {target q} + 1 = invariantCost 2 {target q} N + 3*N/2 := by
  rw [one_exact hq hk]
  obtain ⟨m,hm,h⟩ : ∃ m ≤ q, N = 2*m ∨ N = 2*m+1 := ⟨N/2,by omega,by omega⟩
  rcases h with rfl | rfl
  · rw [even_exact (by omega) hm hk]
    ring_nf
    omega
  rw [odd_exact hq hm hk]
  ring_nf
  omega

theorem finite_saving (hq : 0 < q) (hk : 32*q = 2^k) :
    profileCost 2 {target q} - (invariantCost 2 {target q} (2*q):ℝ)/(2*q) =
      (3:ℝ)/2 - 1/(2*q) := by
  rw [one_exact hq hk,even_exact hq le_rfl hk]
  push_cast
  field_simp
  ring

theorem saving_lower (hq : 0 < q) (hk : 32*q = 2^k) :
    (3:ℝ)/2 - 1/(2*q) ≤ profileCost 2 {target q} - invariantRate 2 {target q} := by
  rw [← finite_saving hq hk]
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity),mul_comm]
  simpa using invariantCost_lower 2 {target q} (2*q)

theorem rounded (hq : 0 < q) (hk : 32*q = 2^k) :
    ⌈invariantRate 2 {target q}⌉₊ + 1 = profileCost 2 {target q} := by
  have he : (1:ℝ)/(2*q) ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [show (1:ℝ) ≤ q by exact_mod_cast hq]
  have hl : ⌈invariantRate 2 {target q}⌉₊ + 1 ≤ profileCost 2 {target q} := by
    have h₁ : 0 < profileCost 2 {target q} := lt_of_lt_of_le (by omega) (one_lower hk)
    apply Nat.add_le_of_le_sub h₁
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub h₁,Nat.cast_one]
    linarith only [he,saving_lower hq hk]
  exact le_antisymm hl (two_row_rounding _).2

end QGCT.Gap.Slices.ManyCopies
