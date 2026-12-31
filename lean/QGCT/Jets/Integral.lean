module

public import QGCT.Jets.Axis
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Integration against a monomial of spectral measures

For every list of derivative orders, take the convolution on the
frequency line of the weighted measures with those orders. We only
need sampling on nonnegative reals. The mass bound is uniform in
the orders, the number of factors and the initial frequency.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

structure Law (p g : ℕ → ℝ) : Prop extends Ladder g where
  nonnegative : ∀ j, 0 ≤ p j
  fin : Summable p
  cap : ∑' k, p k ≤ 1

def coeff (p g : ℕ → ℝ) (r j : ℕ) := p j * g j ^ r

def Axis.factor (A : Axis) (p g : ℕ → ℝ) (r j : ℕ) := p j * A.direction g j r

def run (p g : ℕ → ℝ) (A : Axis) : List ℕ → ℝ → (ℝ → ℝ) → ℝ
  | [], x, f => f x
  | r::w, x, f => ∑' j, A.factor p g r j * run p g A w (x + A.freq j) f

def Test (f : ℝ → ℝ) := ∀ x, 0 ≤ x → ‖f x‖ ≤ 1

variable {p g : ℕ → ℝ} {A : Axis} {f : ℝ → ℝ} {x : ℝ}

@[simp] theorem run_nil (p g : ℕ → ℝ) (A : Axis) (x : ℝ) (f : ℝ → ℝ) :
    run p g A [] x f = f x := rfl

theorem run_cons (p g : ℕ → ℝ) (A : Axis) (r : ℕ) (w : List ℕ) (x : ℝ) (f : ℝ → ℝ) :
    run p g A (r::w) x f = ∑' j, A.factor p g r j * run p g A w (x+A.freq j) f := rfl

namespace Law

variable (h : Law p g)
include h

theorem term (r j : ℕ) {a : ℝ} (ha : ‖a‖ ≤ 1) : ‖coeff p g r j * a‖ ≤ p j := by
  have hp : 0 ≤ coeff p g r j := mul_nonneg (h.nonnegative _) (pow_nonneg (h.lo _) _)
  rw [norm_mul,Real.norm_of_nonneg hp]
  exact (mul_le_of_le_one_right hp ha).trans (mul_le_of_le_one_right (h.nonnegative _)
    (pow_le_one₀ (h.lo _) (h.hi _).le))

theorem bounded (A : Axis) (r j : ℕ) {a : ℝ} (ha : ‖a‖ ≤ 1) :
    ‖A.factor p g r j * a‖ ≤ p j := by
  rw [Axis.factor,norm_mul,norm_mul,Real.norm_of_nonneg (h.nonnegative _),Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (mul_nonneg (h.nonnegative _) (abs_nonneg _)) ha).trans
    (mul_le_of_le_one_right (h.nonnegative _) (A.unit h.toLadder j r))

theorem bound (A : Axis) (w : List ℕ) (hx : 0 ≤ x) (hf : Test f) :
    ‖run p g A w x f‖ ≤ 1 := by
  induction w generalizing x with
  | nil => exact hf x hx
  | cons r w ih =>
    have he (j) := h.bounded A r j (ih (add_nonneg hx (A.lo j)))
    have sm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) he h.fin
    rw [run_cons]
    exact (norm_tsum_le_tsum_norm sm).trans ((sm.tsum_le_tsum he h.fin).trans
      h.cap)

theorem summable (A : Axis) (r : ℕ) (w : List ℕ) (hx : 0 ≤ x) (hf : Test f) :
    Summable (fun j => A.factor p g r j * run p g A w (x+A.freq j) f) :=
  h.fin.of_norm_bounded (fun j => h.bounded A r j (h.bound A w (add_nonneg hx (A.lo j)) hf))

theorem limit_run (A : Axis) (w : List ℕ) (hx : 0 ≤ x) {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, Test (u n)) (hl : ∀ y, 0 ≤ y → Tendsto (fun n => u n y) atTop (𝓝 (f y))) :
    Tendsto (fun n => run p g A w x (u n)) atTop (𝓝 (run p g A w x f)) := by
  induction w generalizing x with
  | nil => exact hl x hx
  | cons r w ih =>
    simp only [run_cons]
    exact tendsto_tsum_of_dominated_convergence h.fin
      (fun j => (ih (add_nonneg hx (A.lo j))).const_mul (A.factor p g r j))
      (Eventually.of_forall fun n j =>
        h.bounded A r j (h.bound A w (add_nonneg hx (A.lo j)) (hu n)))

end Law

end QGCT.Jets
