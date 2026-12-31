module

public import QGCT.Gap.DualWindow

/-!
# Sharp finite-batch inequality on two rows

The paired argument has one whole unit of slack on each self-dual
extension. Integrality gives an additional half unit on odd batch
sizes. This works with any collection of reserve pools restored at
the end of a batch.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N c : ℕ} {S : Pool n} {Z : Multiset (Pool n)}

theorem selfdual_finite (hn : 0 < N) (hs : DualPool S)
    (hr : Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {S}) c) :
    N * profileCost 2 S + 1 ≤ c + N := by
  have h := dual_window S
  rw [asymmetry,ite_eq_left hs] at h
  have hp := one_div_pos.mpr (Nat.cast_pos.mpr (slots_pos (n+1)) : (0:ℝ) < slots (n+1))
  have hl : (profileCost 2 S : ℝ) < invariantRate 2 S + 1 := by
    push_cast at h
    linarith only [h,hp]
  have hh : (N:ℝ) * profileCost 2 S < c + N := by
    linarith only [mul_lt_mul_of_pos_left hl (Nat.cast_pos.mpr hn), invariant_reserve_bound hr]
  exact Nat.succ_le_of_lt (by exact_mod_cast hh)

theorem two_row_reserve (hn : 0 < N)
    (hr : Run (invariantRules n 2) (Z+N • {∅}) (Z+N • {S}) c) :
    N * profileCost 2 S + 1 ≤ c + 3*N/2 := by
  by_cases hs : DualPool S
  · have hh := selfdual_finite hn hs hr
    omega
  obtain ⟨g,hg,_,hh⟩ := extended_reserve hr
  rw [asymmetry,ite_eq_right hs,mul_one] at hh
  have hl (a) : N * profileCost 2 S + 1 ≤ g a + 2*N := by
    have hx := selfdual_finite hn (dualSystem_isDual a S) (hg a)
    have hy := Nat.mul_le_mul_left N (dualSystem_comparison a S).2
    rw [Nat.mul_add,Nat.mul_one] at hy
    rw [dual_exact (dualSystem_isDual a S)] at hx
    omega
  have h₁ := hl false
  have h₂ := hl true
  omega

theorem two_row_integral (S : Pool n) (hn : 0 < N) :
    N * profileCost 2 S + 1 ≤ invariantCost 2 S N + 3*N/2 :=
  two_row_reserve hn ((cost_spec (profile_access n 2 1 0) S N).left 0)

end QGCT.Gap.Slices
