module

public import QGCT.Spans.Rate
public import QGCT.Locality.Layers

/-!
# Rank reward and unpaid mass of a linear space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def unpaid (r : Row n) (C : Code n) := r.value Set.univ - r.value (base C)

def target (r : Row n) := r.value Set.univ - r.value (inputs n)

def weightAt (d : ℕ) (C : Code n) (R : Finset (BitString n)) :=
  max 0 (1 - massAt d C R)

def reward (k : ℕ) (r : Row n) := target r / (2 * (k:ℝ))

def score (k d : ℕ) (r : Row n) (C : Code n) :=
  (depth C r.points:ℝ)*reward k r + weightAt d C r.points * unpaid r C

theorem target_pos (r : Row n) : 0 ≤ target r :=
  sub_nonneg.mpr (r.mono (Set.subset_univ _))

theorem reward_pos (k : ℕ) (r : Row n) : 0 ≤ reward k r :=
  div_nonneg (target_pos r) (by positivity)

theorem unpaid_pos (r : Row n) (C : Code n) : 0 ≤ unpaid r C :=
  sub_nonneg.mpr (r.mono (Set.subset_univ _))

theorem unpaid_le (r : Row n) (C : Code n) : unpaid r C ≤ target r :=
  sub_le_sub le_rfl (r.mono (in_base C))

theorem mass_pos (d : ℕ) (C : Code n) (R : Finset (BitString n)) :
    0 ≤ massAt d C R := div_nonneg (by positivity) (scale_pos d).le

theorem mass_mono (d : ℕ) (R : Finset (BitString n)) (h : C.words ⊆ D.words) :
    massAt d D R ≤ massAt d C R :=
  div_le_div_of_nonneg_right (by exact_mod_cast card_le_card (outside_anti h R)) (scale_pos d).le

theorem wt_mono (d : ℕ) (R : Finset (BitString n)) (h : C.words ⊆ D.words) :
    weightAt d C R ≤ weightAt d D R :=
  max_le_max le_rfl (sub_le_sub le_rfl (mass_mono d R h))

theorem wt_pos (d : ℕ) (C : Code n) (R : Finset (BitString n)) : 0 ≤ weightAt d C R :=
  le_max_left _ _

theorem wt_le (d : ℕ) (C : Code n) (R : Finset (BitString n)) : weightAt d C R ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (mass_pos d C R))

theorem wt_zero (h : ¬ active d C R) : weightAt d C R = 0 :=
  max_eq_left (sub_nonpos.mpr (le_of_not_ge h))

theorem wt_difference (h : active (d+1) C R) :
    weightAt (d+1) C R - weightAt d C R ≤ massAt (d+1) C R := by
  have he : massAt d C R = 2 * massAt (d+1) C R := by
    unfold massAt scale
    rw [pow_succ]
    ring
  rw [weightAt,max_eq_right (sub_nonneg.mpr h)]
  linarith only [he,show 1 - massAt d C R ≤ weightAt d C R from le_max_right _ _]

theorem score_diff (r : Row n) (k : ℕ) (h : active (d+1) C r.points) :
    score k (d+1) r C - score k d r C ≤ target r * massAt (d+1) C r.points := by
  simp only [score,add_sub_add_left_eq_sub,← sub_mul]
  exact (mul_le_mul_of_nonneg_right (wt_difference h) (unpaid_pos r C)).trans
    ((mul_le_mul_of_nonneg_left (unpaid_le r C) (mass_pos _ _ _)).trans_eq (mul_comm _ _))

end QGCT.Spans
