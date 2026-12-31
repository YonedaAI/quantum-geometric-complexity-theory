module

public import QGCT.Jets.Window

/-!
# Polynomial relations at integer times force vanishing at each atom

The argument tolerates an arbitrary initial interval of missing
observations. No assumption on the rate of increase of the ladder
or on the decay of its individual weights is needed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

open Real

def samples (p g : ℕ → ℝ) (A : Axis) (r m : ℕ) :=
  ∑' j, A.factor p g r j * exp (-(A.freq j))^m

def snapshot (p g : ℕ → ℝ) (A : Axis) (m r : ℕ) := samples p g A r m
def read (p g : ℕ → ℝ) (A : Axis) (P : Expr) (t : ℝ) (n m : ℕ) :=
  reduce P (fun w => run p g A w 0 (window t n m))

variable {p g : ℕ → ℝ} {A : Axis} {t : ℝ}

theorem window_zero (p g : ℕ → ℝ) (A : Axis) (w : List ℕ) (t x : ℝ) (m : ℕ) :
    run p g A w x (window t 0 m) = exp (-x)^m * product (snapshot p g A m) w := by
  induction w generalizing x with
  | nil => simp [window]
  | cons r w ih =>
    rw [run_cons,product_cons,snapshot,samples,← tsum_mul_right,← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [ih,neg_add,exp_add,mul_pow]
    ring

theorem read_zero (p g : ℕ → ℝ) (A : Axis) (P : Expr) (t : ℝ) (m : ℕ) :
    read p g A P t 0 m = value P (snapshot p g A m) := by
  simp only [read,window_zero,neg_zero,exp_zero,one_pow,one_mul,value]

theorem Law.read_rec (h : Law p g) (A : Axis) (ht : 0 ≤ t) (P : Expr) (n m : ℕ) :
    read p g A P t (n+1) m =
      (1-exp (-t)^2) * read p g A P t n m +
      (2*exp (-t)) * read p g A P t n (m+1) +
      (-1) * read p g A P t n (m+2) := by
  simp only [read,h.run_window A ht _ le_rfl,reduce_add,reduce_mul]

theorem run_spike (p g : ℕ → ℝ) (A : Axis) (w : List ℕ) (x t c : ℝ) :
    run p g A w x (fun z => c * spike t z) = c * run p g A w x (spike t) := by
  induction w generalizing x with
  | nil => rfl
  | cons r w ih =>
    rw [run_cons,run_cons,← tsum_mul_left]
    exact tsum_congr fun j => by rw [ih]; ring

theorem Law.read_limit (h : Law p g) (A : Axis) (ht : 0 ≤ t) (P : Expr) (m : ℕ) :
    Tendsto (fun n => read p g A P t n m) atTop (𝓝 (exp (-t)^m * weightAt p g A P t)) := by
  rw [weightAt,← reduce_mul]
  apply reduce_limit
  intro w
  rw [atom,← run_spike]
  exact h.limit_run A w le_rfl (fun n => window_test ht n m) (fun _ hx => window_limit ht hx m)

theorem Law.extraction (h : Law p g) (A : Axis) {P : Expr}
    (hz : ∀ᶠ m in atTop, value P (snapshot p g A m) = 0) (ht : 0 ≤ t) :
    weightAt p g A P t = 0 := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 hz
  have he (n m : ℕ) (hm : M ≤ m) : read p g A P t n m = 0 := by
    induction n generalizing m with
    | zero => rw [read_zero,hM m hm]
    | succ n ih =>
      rw [h.read_rec A ht,ih m hm,ih (m+1) (by omega),ih (m+2) (by omega)]
      ring
  have hl := h.read_limit A ht P M
  simp only [he _ M le_rfl] at hl
  exact (mul_eq_zero.mp (tendsto_nhds_unique hl tendsto_const_nhds)).resolve_left
    (by positivity)

end QGCT.Jets
