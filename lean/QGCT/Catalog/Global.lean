module

public import QGCT.Catalog.Binomial
public import QGCT.Catalog.NearOptimal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The width of a menu covering the entire price table

Write N = 2^(2^n). Reaching the full range of Boolean gate prices requires
N − O(√N) address bits for arbitrary unions of principal downsets. The
upper bound allows every fixed-cardinality set of noninput functions.
The lower bound takes a middle layer above the two-half base.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

theorem middle_bound (n : ℕ) :
    2^n ≤ (n+1) * n.choose (n/2) := by
  rw [← Nat.sum_range_choose]
  refine (Finset.sum_le_sum (g := fun _ => n.choose (n/2)) ?_).trans (by simp)
  exact fun i _ => Nat.choose_le_middle i n

theorem menu_binomial_upper (m R : ℕ) :
    menuWidth m R ≤ Nat.clog 2 ((2^(2^m)-m).choose ((2^(2^m)-m)/2)) := by
  apply Finset.sup_le
  intro a _
  exact Nat.clog_mono_right 2 ((binomial_upper m a.val).trans (Nat.choose_le_middle _ _))

theorem menu_upper (m R : ℕ) : menuWidth m R ≤ 2^(2^m)-m :=
  (menu_binomial_upper m R).trans (Nat.clog_le_of_le_pow (Nat.choose_le_two_pow _ _))

theorem FullInterval.menu_lower {B : Pool m} {R : ℕ}
    (h : FullInterval B) (hr : poolCost B + (2^(2^m) - B.ncard)/2 < R) :
    Nat.clog 2 ((2^(2^m) - B.ncard).choose ((2^(2^m) - B.ncard)/2)) ≤ menuWidth m R := by
  have hu := width_le_menu m (⟨_,hr⟩ : Fin R)
  exact (Nat.clog_mono_right 2 (h.binomial _)).trans hu

theorem FullInterval.global_bound {B : Pool m} {R : ℕ} (h : FullInterval B)
    (hm : 0 < m) (hr : 2^(2^m)-m ≤ R) :
    2^(2^m) ≤ menuWidth m R + B.ncard + 2^m := by
  have hb := h.cost (S := B) Set.Subset.rfl
  let L := 2^(2^m) - B.ncard
  by_cases hz : L = 0
  · exact (Nat.le_of_sub_eq_zero hz).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  have hL : L+1 ≤ 2^(2^m) := by unfold L; omega
  have hc : Nat.clog 2 (L.choose (L/2)) ≤ menuWidth m R :=
    h.menu_lower (by unfold L at hz; omega)
  have hd : L ≤ 2^m + menuWidth m R := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_add]
    exact (middle_bound L).trans (Nat.mul_le_mul hL
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hc))
  unfold L at hd
  omega

/-- Complete threshold menus need nearly one bit per Boolean function. -/
theorem global_width {R : ℕ} (hr : 2^(2^(m+1))-(m+1) ≤ R) :
    2^(2^(m+1)) ≤ menuWidth (m+1) R + 2 * 2^(2^m) + 2*(m+1) + 2^(m+1) ∧
    menuWidth (m+1) R ≤ 2^(2^(m+1))-(m+1) := by
  refine ⟨?_, menu_upper _ _⟩
  have hu := (Halves.full m).global_bound (Nat.succ_pos _) hr
  have := Halves.base_size m
  omega

/-- With N functions and positive arity the additive loss is at most 4√N. -/
theorem global_sqrt {R : ℕ} (hr : 2^(2^(m+1))-(m+1) ≤ R) :
    2^(2^(m+1)) ≤ menuWidth (m+1) R + 4 * 2^(2^m) := by
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hn : 2^(m+1) ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) hm
  have hh := (global_width hr).1
  have ha : 2*(m+1) ≤ 2^(m+1) := by rw [Nat.pow_succ]; omega
  omega

end QGCT.Catalog
