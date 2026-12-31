module

public import QGCT.Gap.FiniteSharp

/-!
# Minimum resources for attaining the normalized optimum

These obstructions apply to all optimal submodular prices and to
executions with any restored reserve. They make no assumption that
the specific finite examples already attain the limiting optimum.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.ManyCopies

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {q k N c e b : ℕ}

theorem resource (hq : 0 < q) (hk : 32*q = 2^k)
    (he : 2*(N*profileCost 2 {target q})+e ≤ 2*c+3*N)
    (hc : (N:ℝ)*invariantRate 2 {target q} = c) : e*q ≤ N := by
  have hl : (2:ℝ)*(N*profileCost 2 {target q})+e ≤ 2*c+3*N := by exact_mod_cast he
  rw [← hc] at hl
  have hp := saving_lower hq hk
  rw [sub_le_comm,le_div_iff₀ (by positivity)] at hp
  have ht : (e:ℝ)*q ≤ N := by
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) q),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) N)]
  exact_mod_cast ht

theorem reserve_lower (hq : 0 < q) (hk : 32*q = 2^k) (hn : 0 < N)
    {Z : Multiset (Pool (4+128*q))}
    (hr : Run (invariantRules (4+128*q) 2) (Z+N • {∅}) (Z+N • {{target q}}) c)
    (hc : (N:ℝ)*invariantRate 2 {target q} = c) : (2+N%2)*q ≤ N := by
  have hl := two_row_reserve hn hr
  exact resource hq hk (by omega) hc

theorem period_lower (hq : 0 < q) (hk : 32*q = 2^k) (hn : 0 < N)
    (hc : (invariantCost 2 {target q} N : ℝ) = N*invariantRate 2 {target q}) :
    (2+N%2)*q ≤ N := by
  have hl := two_row_integral {target q} hn
  exact resource hq hk (by omega) hc.symm

theorem budget_lower (hq : 0 < q) (hk : 32*q = 2^k) (hb : 0 < b)
    {p : SubmodPrice (4+128*q) b} (hp : AttainsProfile 2 {target q} p) :
    (2-b%2)*q ≤ b := by
  have hc : (b:ℝ)*invariantRate 2 {target q} = p.value {target q} := by
    rw [← hp.2,mul_div_cancel₀ _ (by positivity)]
  have hl : 2*(b*profileCost 2 {target q}) < 2*p.value {target q} + 3*b := by
    have hh : (2:ℝ)*(b*profileCost 2 {target q}) < 2*p.value {target q} + 3*b := by
      rw [← hc]
      linarith only [mul_lt_mul_of_pos_left (two_row_saving {target q}) (Nat.cast_pos.mpr hb)]
    exact_mod_cast hh
  have h₁ := Nat.mod_add_div b 2
  exact resource hq hk (by omega) hc

end QGCT.Gap.Slices.ManyCopies
