module

public import QGCT.Cycles.LineRate

/-!
# Exact one-dimensional coarea on any ordered grid

Each successive interval measures its own variation. The sum of
variations on one edge is at most its length, including edges that
reach outside the grid.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

variable (g : ℕ → ℝ)

def gap (k : ℕ) := g (k+1) - g k

def ramp (k : ℕ) (x : ℝ) := max 0 (x - g k) - max 0 (x - g (k+1))

theorem gap_nonneg (hg : Monotone g) (k : ℕ) : 0 ≤ gap g k :=
  sub_nonneg.mpr (hg (Nat.le_succ k))

theorem ramp_start (hg : Monotone g) {x : ℝ} (h : x ≤ g k) : ramp g k x = 0 := by
  rw [ramp,max_eq_left (sub_nonpos.mpr h),
    max_eq_left (sub_nonpos.mpr (h.trans (hg (Nat.le_succ _)))),sub_zero]

theorem ramp_end (hg : Monotone g) {x : ℝ} (h : g (k+1) ≤ x) :
    ramp g k x = gap g k := by
  rw [ramp,max_eq_right (sub_nonneg.mpr ((hg (Nat.le_succ _)).trans h)),
    max_eq_right (sub_nonneg.mpr h),gap]
  ring

theorem ramp_mono (hg : Monotone g) (k : ℕ) : Monotone (ramp g k) := by
  intro x y h
  have hk := hg (Nat.le_succ k)
  simp only [ramp,max_def]
  split_ifs <;> linarith

theorem ramp_nonneg (hg : Monotone g) (k : ℕ) (x : ℝ) : 0 ≤ ramp g k x :=
  sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_left (hg (Nat.le_succ k)) _))

theorem ramp_le (hg : Monotone g) (k : ℕ) (x : ℝ) : ramp g k x ≤ gap g k := by
  rcases le_total x (g (k+1)) with h|h
  · exact (ramp_mono g hg k h).trans_eq (ramp_end g hg le_rfl)
  exact (ramp_end g hg h).le

theorem ramps (n : ℕ) (x : ℝ) :
    ∑ k ∈ range n, ramp g k x = max 0 (x-g 0) - max 0 (x-g n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,ramp]; ring

theorem sum_ramp_le (hg : Monotone g) (n : ℕ) {x y : ℝ} (h : y ≤ x) :
    ∑ k ∈ range n, |ramp g k x - ramp g k y| ≤ |x - y| := by
  rw [sum_congr rfl (g := fun k => ramp g k x - ramp g k y)
    (fun k _ => abs_of_nonneg (sub_nonneg.mpr (ramp_mono g hg k h))),
    sum_sub_distrib,ramps,ramps,abs_of_nonneg (sub_nonneg.mpr h)]
  simp only [max_def]
  split_ifs <;> linarith

theorem sum_abs_ramp (hg : Monotone g) (n : ℕ) (x y : ℝ) :
    ∑ k ∈ range n, |ramp g k x - ramp g k y| ≤ |x - y| := by
  rcases le_total y x with h|h
  · exact sum_ramp_le g hg _ h
  simpa only [abs_sub_comm y x,abs_sub_comm (ramp g _ y) (ramp g _ x)] using
    sum_ramp_le g hg n h

def weighted (η : Rate) (F : List Bool → K) (n : ℕ) :=
  ∑ k ∈ range (n+1), gap g k * η.pay (slice F k (n-k)).rank

theorem weighted_tail (η : Rate) (F : List Bool → K) (n : ℕ) :
    weighted g η F n = ∑ k ∈ range n, gap g k * η.pay (slice F k (n-k)).rank := by
  rw [weighted,sum_range_succ,η.free,mul_zero,add_zero]
  exact (rank_le_card_width _).trans (by simp [Config])

theorem weighted_unit (η : Rate) (F : List Bool → K) (n : ℕ) :
    weighted Nat.cast η F n = price η F n := by
  simp [weighted,price,gap]


end Line

end QGCT.Cycles
