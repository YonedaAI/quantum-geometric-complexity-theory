module

public import QGCT.Jets.Sparse
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential moment generating function and its actual derivatives
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real

def term (p g : ℕ → ℝ) (r j : ℕ) (x : ℝ) := coeff p g r j * exp (g j * x)
def jet (p g : ℕ → ℝ) (r : ℕ) (x : ℝ) := ∑' j, term p g r j x
def signal (p g : ℕ → ℝ) := jet p g 0

theorem term_derivative (p g : ℕ → ℝ) (r j : ℕ) (x : ℝ) :
    HasDerivAt (term p g r j) (term p g (r+1) j x) x := by
  have hd := (((hasDerivAt_id' x).const_mul (g j)).exp).const_mul (coeff p g r j)
  have he : term p g (r+1) j x = coeff p g r j * (exp (g j*x)*(g j*1)) := by
    unfold term coeff
    ring
  rw [he]
  exact hd

theorem jet_sample (p g : ℕ → ℝ) (r m : ℕ) :
    jet p g r (-(m:ℝ)) = heat p g r m := by
  unfold jet heat
  refine tsum_congr fun j => ?_
  rw [term,show g j * -(m:ℝ) = m * -(g j) by ring,exp_natCast_mul]

namespace Law

variable {p g : ℕ → ℝ} (h : Law p g)
include h

theorem dominates (r j : ℕ) {x y : ℝ} (hpos : 0 ≤ y) (hx : x ≤ y) :
    ‖Jets.term p g r j x‖ ≤ p j * exp y := by
  have hc := h.term r j (show ‖(1:ℝ)‖ ≤ 1 by simp)
  rw [mul_one] at hc
  rw [Jets.term,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul hc (exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left hx (h.lo j)).trans
      (mul_le_of_le_one_left hpos (h.hi j).le))) (exp_pos _).le (h.nonnegative _)

theorem has_jet (r : ℕ) (x : ℝ) : HasSum (fun j => Jets.term p g r j x) (jet p g r x) :=
  ((h.fin.mul_right (exp |x|)).of_norm_bounded
    (fun j => h.dominates r j (abs_nonneg x) (le_abs_self x))).hasSum

theorem derivative (r : ℕ) (x : ℝ) :
    HasDerivAt (jet p g r) (jet p g (r+1) x) x := by
  let B := |x|+1
  have hx : x ∈ Set.Iio B := by
    change x < |x|+1
    linarith [le_abs_self x]
  exact hasDerivAt_tsum_of_isPreconnected (g := Jets.term p g r) (g' := Jets.term p g (r+1))
    (h.fin.mul_right (exp B)) isOpen_Iio isPreconnected_Iio
    (fun _ _ _ => term_derivative _ _ _ _ _)
    (fun j y hy => h.dominates _ j (by unfold B; positivity) (le_of_lt hy))
    hx (h.has_jet _ _).summable hx

theorem derivatives (r : ℕ) : iteratedDeriv r (signal p g) = jet p g r := by
  induction r with
  | zero => rw [iteratedDeriv_zero,signal]
  | succ r ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun x => (h.derivative r x).deriv

theorem differential (hp : ∀ k, 0 < p k) :
    AlgebraicIndependent ℝ (fun r => iteratedDeriv r (signal p g)) := by
  apply algebraicIndependent_iff.mpr
  intro q hq
  apply (algebraicIndependent_iff.mp (h.independent hp))
  funext m
  have he := congrFun hq (-(m:ℝ))
  rw [at_point] at he ⊢
  simpa only [h.derivatives,jet_sample,Pi.zero_apply] using he

end Law

end QGCT.Jets
