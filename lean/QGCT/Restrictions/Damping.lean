module

public import QGCT.Restrictions.Channel

/-!
# Decay of a balanced test at small and large effective degrees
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

def pairSign (g : BooleanFunction r) (z w : BitString r) := sign (g z) * sign (g w)

def balanced (g : BooleanFunction r) := (cube r).mean (fun z => sign (g z)) = 0

def response (μ : Law (Axis r)) (d : ℕ) (g : BooleanFunction r) :=
  (cube r).mean fun z => (cube r).mean fun w => pairSign g z w * kernel μ z w ^ d

variable {μ : Law (Axis r)} {t : ℝ} {g : BooleanFunction r}

theorem balanced.mean_pair (hg : balanced g) :
    (cube r).mean (fun z => (cube r).mean fun w => pairSign g z w) = 0 := by
  unfold pairSign
  rw [← mean_sq _ (fun z => sign (g z)),show _ = (0:ℝ) from hg]
  norm_num

theorem Rate.upper (h : Rate μ t) (d : ℕ) (g : BooleanFunction r) :
    response μ d g ≤ 1 := by
  refine Law.le_const _ (fun z => Law.le_const _ fun w => ?_)
  exact (mul_le_of_le_one_left (h.power d z w).1 (product_bounds (g z) (g w)).2).trans
    (h.power d z w).2

theorem Rate.small (h : Rate μ t) (d : ℕ) (hg : balanced g) :
    response μ d g ≤ 2*d*t := by
  unfold response
  have hh := hg.mean_pair
  refine (sub_zero _).symm.le.trans ?_
  rw [← hh,← Law.sub]
  apply Law.le_const
  intro z
  rw [← Law.sub]
  apply Law.le_const
  intro w
  apply le_trans _ (h.near d z w)
  unfold pairSign
  nlinarith only [(product_bounds (g z) (g w)).1,(h.power d z w).2]

theorem cube_atom (z : BitString r) : (cube r).prob (fun y => y = z) = 1/(2:ℝ)^r := by
  rw [Law.atom]
  simp [cube,Law.uniform]

theorem Rate.large (h : Rate μ t) {L : ℝ} (hl : 0 ≤ L) (hd : L*r ≤ d*t)
    (hw : L ≤ 2^r) (g : BooleanFunction r) : L * response μ d g ≤ 2 := by
  unfold response
  rw [← Law.scale]
  apply Law.le_const
  intro z
  rw [← Law.scale]
  let D := fun w : BitString r => if w = z then (1:ℝ) else 0
  have hh : (cube r).mean (fun w => 1 + L*D w) ≤ 2 := by
    rw [Law.add,Law.scale,Law.const]
    have ha : (cube r).mean D = 1/(2:ℝ)^r := by
      refine Eq.trans ?_ (cube_atom z)
      apply mean_congr
      intro y
      by_cases hy : y = z <;> simp [D,hy]
    rw [ha,mul_one_div]
    linarith [(div_le_one (show (0:ℝ)<2^r by positivity)).mpr hw]
  refine le_trans (Law.mono _ (fun w => ?_)) hh
  have hs : pairSign g z w * kernel μ z w ^ d ≤ kernel μ z w ^ d :=
    mul_le_of_le_one_left (h.power _ _ _).1 (product_bounds _ _).2
  refine (mul_le_mul_of_nonneg_left hs hl).trans ?_
  by_cases he : w = z
  · simp only [D,he,↓reduceIte,mul_one]
    exact (mul_le_of_le_one_right hl (h.power d z z).2).trans (by linarith)
  simpa [D,he] using h.far hd (Ne.symm he)

end QGCT.Restrictions
