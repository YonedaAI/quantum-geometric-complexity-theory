module

public import QGCT.Contrast.Law

/-!
# Pushing probability distributions through separate row and column maps
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Matrix
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def wire (r : I → K) : Matrix I K ℝ := .of fun i k => if r i = k then 1 else 0

def push (r : I → K) (s : J → L) (w : Matrix I J ℝ) :=
  (wire r).transpose * w * wire s

omit [Fintype K] in
theorem push_rank (r : I → K) (s : J → L) (w : Matrix I J ℝ) :
    (push r s w).rank ≤ w.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem mean_right (s : J → L) (w : Matrix I J ℝ) (f : I → L → ℝ) :
    mean (w * wire s) f = mean w (fun i j => f i (s j)) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mul_apply,sum_mul]
  rw [sum_comm]
  simp [wire,ite_mul,mul_ite]

theorem mean_left (r : I → K) (w : Matrix I J ℝ) (f : K → J → ℝ) :
    mean ((wire r).transpose * w) f = mean w (fun i j => f (r i) j) := by
  unfold mean
  rw [sum_comm,sum_comm (f:=fun i j => w i j * f (r i) j)]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply,Matrix.transpose_apply,sum_mul]
  rw [sum_comm]
  simp [wire,ite_mul]

theorem mean_push (r : I → K) (s : J → L) (w : Matrix I J ℝ) (f : K → L → ℝ) :
    mean (push r s w) f = mean w (fun i j => f (r i) (s j)) := by
  rw [push,mean_right,mean_left]

theorem push_law (r : I → K) (s : J → L) {w : Matrix I J ℝ} (hw : Law w) :
    Law (push r s w) where
  pos k l := by
    simp only [push,Matrix.mul_apply,Matrix.transpose_apply]
    refine sum_nonneg fun j _ => mul_nonneg (sum_nonneg fun i _ => mul_nonneg ?_ (hw.pos i j)) ?_
    · simp [wire];split <;> simp
    simp [wire];split <;> simp
  total := by
    have hh := mean_push r s w (fun _ _ => 1)
    rw [mean_const hw] at hh
    simpa only [mean,mul_one] using hh
end QGCT.Contrast
