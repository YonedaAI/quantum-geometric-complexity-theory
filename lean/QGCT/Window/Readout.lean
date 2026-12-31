module

public import QGCT.Window.Transfer

/-!
# Robust probability, rank and transmission tests on a common list
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Window

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Batch QGCT.Masking QGCT.Moments QGCT.Voting

variable {n m q s : ℕ} {f : BooleanFunction n} {H : BooleanFunction n → Prop}

open QGCT.TensorPricing

def tagCut (m : ℕ) := (3*m+3)/4 + 1

theorem tag_le (m : ℕ) : tagCut m ≤ m+1 := by unfold tagCut; omega

theorem tag_rank_iff (b : Fin m → Bool) :
    (Phase.pointed b).rank < tagCut m ↔ 4 * Phase.count b < 3*m := by
  rw [Phase.rank_pointed,tagCut]
  omega

def rankTest : Reading := fun m b => (Phase.pointed b).rank < tagCut m

theorem reliable_rank : Reliable rankTest where
  accepts _ _ h := (tag_rank_iff _).mpr h.2
  excludes := by
    intro m hm h
    have he := (tag_rank_iff _).mp h
    rw [all_count] at he
    omega

theorem count_upper (hm : 0 < m) (b : Fin m → Bool) :
    4 * Phase.born b < 3 ↔ 4 * Phase.count b < 3*m := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [Phase.born_eq, Fintype.card_fin, ← mul_div_assoc, div_lt_iff₀ hp]
  norm_cast

def probabilityTest : Reading := fun _ b => 4 * Phase.born b < 3

theorem reliable_probability : Reliable probabilityTest where
  accepts hm _ h := (count_upper hm _).mpr h.2
  excludes := by
    intro m hm h
    have he := (count_upper hm _).mp h
    rw [all_count] at he
    omega

abbrev Instrument := (m : ℕ) → (Fin m → Bool) → ℝ

def threshold (v : Instrument) : Reading := fun m b => v m b < 7/8

/-- An adversarial absolute perturbation of one eighth is allowed. -/
theorem reliable_threshold (v : Instrument)
    (hv : ∀ m, 0 < m → ∀ b, |v m b - Phase.born b| ≤ 1/8) : Reliable (threshold v) where
  accepts := by
    intro m hm b h
    have hp := (count_upper hm _).mpr h.2
    have hb := (abs_le.mp (hv m hm b)).2
    unfold threshold
    linarith
  excludes := by
    intro m hm h
    have hb := (abs_le.mp (hv m hm (fun _ => true))).1
    rw [Phase.born_eq,Fintype.card_fin,all_count,div_self (by positivity)] at hb
    unfold threshold at h
    linarith

variable {E : Type*} [PseudoMetricSpace E]

def bondTest (x y : E) : Reading := fun m b =>
  twoSitePrice x y (Phase.pointed b) < dist x y * bits (tagCut m)

theorem bond_iff_rank {x y : E} (hxy : 0 < dist x y) (b : Fin m → Bool) :
    bondTest x y m b ↔ rankTest m b := by
  unfold bondTest twoSitePrice rankTest
  rw [mul_lt_mul_iff_right₀ hxy]
  have hr : 0 < (Phase.pointed b).rank := by rw [Phase.rank_pointed]; omega
  have hk : 0 < tagCut m := Nat.succ_pos _
  constructor
  · exact fun he => lt_of_not_ge fun hn => he.not_ge (bits_mono hk hn)
  intro h
  unfold bits
  exact div_lt_div_of_pos_right (Real.log_lt_log (by positivity) (by exact_mod_cast h))
    (Real.log_pos (by norm_num))

theorem reliable_bond {x y : E} (hxy : 0 < dist x y) : Reliable (bondTest x y) where
  accepts hm b h := (bond_iff_rank hxy b).mpr (reliable_rank.accepts hm b h)
  excludes hm h := reliable_rank.excludes hm ((bond_iff_rank hxy _).mp h)
end QGCT.Window
