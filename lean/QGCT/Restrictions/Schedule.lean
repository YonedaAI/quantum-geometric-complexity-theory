module

public import QGCT.Restrictions.Damping

/-!
# At most one exceptional scale for each Walsh degree
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Restrictions

open Cuts Locality Masking Moments
open Masking.Rigidity

variable {n m k r d : ℕ}

variable {L : ℕ}

structure Schedule (r L : ℕ) where
  μ : Fin L → Law (Axis r)
  t : Fin L → ℝ
  rate (i : Fin L) : Rate (μ i) (t i)
  length : 0 < L
  space : L ≤ 2^r
  split {i j : Fin L} (h : i < j) : r*(L:ℝ)^2*t j ≤ t i

namespace Schedule

variable (S : Schedule r L)

def bad (d : ℕ) (i : Fin L) :=
  1 < (d:ℝ) * S.t i * L ∧ (d:ℝ) * S.t i < L*(r:ℝ)

def Fast (n : ℕ) := ∀ i, L*(r:ℝ) ≤ n*S.t i

theorem unique {i j : Fin L} (h : i < j) (hi : S.bad d i) (hj : S.bad d j) : False := by
  have he := mul_le_mul_of_nonneg_left (S.split h) (Nat.cast_nonneg (α := ℝ) d)
  have hr := (S.rate i).dim
  have hp := S.length
  have hh := mul_lt_mul_of_pos_right hj.1 (by positivity : (0:ℝ) < L*(r:ℝ))
  linarith only [he,hi.2,hh]

theorem rare (d : ℕ) : (univ.filter (S.bad d)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  rcases lt_trichotomy i j with h|h|h
  · exact (S.unique h (mem_filter.mp hi).2 (mem_filter.mp hj).2).elim
  · exact h
  exact (S.unique h (mem_filter.mp hj).2 (mem_filter.mp hi).2).elim

theorem control (d : ℕ) {g : BooleanFunction r} (hg : balanced g) (i : Fin L) :
    L * response (S.μ i) d g ≤ 2 + if S.bad d i then (L:ℝ) else 0 := by
  split
  · have hh := mul_le_mul_of_nonneg_left ((S.rate i).upper d g)
      (Nat.cast_nonneg (α := ℝ) L)
    linarith
  rename_i h
  rw [add_zero]
  by_cases he : L*(r:ℝ) ≤ d*S.t i
  · exact (S.rate i).large (by positivity) he (by exact_mod_cast S.space) _
  have ha : d*S.t i*(L:ℝ) ≤ 1 := le_of_not_gt fun h' => h ⟨h',lt_of_not_ge he⟩
  linarith only [ha,mul_le_mul_of_nonneg_left ((S.rate i).small d hg)
    (Nat.cast_nonneg (α := ℝ) L)]

theorem sum (d : ℕ) {g : BooleanFunction r} (hg : balanced g) :
    ∑ i, response (S.μ i) d g ≤ 3 := by
  have h := sum_le_sum (s := univ) fun i _ => S.control d hg i
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  have hu : ((univ.filter (S.bad d)).card:ℝ) ≤ 1 := by exact_mod_cast S.rare d
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by exact_mod_cast S.length)
  linarith only [h,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) L)]

end Schedule

end QGCT.Restrictions
