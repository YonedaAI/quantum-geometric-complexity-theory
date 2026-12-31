module

public import QGCT.Quantum.SatNeighborProcess

/-!
# An arbitrary symmetric positive adversary
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

variable {X A Z : Type*} [Fintype X] [Fintype A] [Fintype Z]
    {W : X → X → ℝ} {D : Process X A Z} {T : ℕ}
/-- Weighted total on directed edges of the instance graph. -/
def total (W F : X → X → ℝ) := ∑ x, ∑ y, W x y * F x y

def mass (W : X → X → ℝ) := ∑ x, ∑ y, W x y

lemma total_const (W : X → X → ℝ) (r : ℝ) : total W (fun _ _ => r) = mass W * r := by
  simp only [total,mass,sum_mul]

lemma total_plus (W F G : X → X → ℝ) :
    total W (fun x y => F x y + G x y) = total W F + total W G := by
  simp only [total,mul_add,sum_add_distrib]

lemma total_scale (W F : X → X → ℝ) (r : ℝ) :
    total W (fun x y => r * F x y) = r * total W F := by
  simp only [total,mul_sum,mul_left_comm r]

lemma total_swap (h : ∀ x y, W x y = W y x) (F : X → X → ℝ) :
    total W (fun x y => F y x) = total W F := by
  rw [total,sum_comm,total]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [h y x]

lemma total_mono (hw : ∀ x y, 0 ≤ W x y) {F G : X → X → ℝ}
    (h : ∀ x y, W x y ≠ 0 → F x y ≤ G x y) : total W F ≤ total W G := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases he : W x y = 0
  · simp [he]
  exact mul_le_mul_of_nonneg_left (h x y he) (hw x y)

namespace Process

/-- Weighted mean of the address-incidence function under the actual
Born distribution just before a query. -/
def access (D : Process X A Z) (W : X → X → ℝ) (t : ℕ) :=
  ∑ x, ∑ u : (A × Z) × Bool,
    addressIncidence (W x) (D.oracle t x) (D.oracle t) u.1.1 * ‖D.state t x u‖ ^ 2

def strain (D : Process X A Z) (W : X → X → ℝ) (t : ℕ) :=
  total W fun x y => ‖D.state t x - D.state t y‖ ^ 2

lemma access_eq (D : Process X A Z) (W : X → X → ℝ) (t : ℕ) :
    D.access W t = total W (fun x y =>
      ‖differenceProjection Z (D.oracle t x) (D.oracle t y) (D.state t x)‖ ^ 2) :=
  sum_congr rfl fun _ _ => (weighted_difference_mass _ _ _ _).symm

lemma step (D : Process X A Z) (hw : ∀ x y, 0 ≤ W x y)
    (hs : ∀ x y, W x y = W y x) (t : ℕ) :
    D.strain W (t+1) ≤ D.strain W t + (4 * D.access W t + 2 * total W (D.motion t)) := by
  let q := fun x y =>
    ‖differenceProjection Z (D.oracle t x) (D.oracle t y) (D.state t x)‖ ^ 2
  refine le_trans (total_mono hw (fun x y _ => D.progress t x y)) ?_
  rw [total_plus,total_plus,total_scale,total_plus,total_scale,total_swap hs q,
    strain,access_eq]
  exact le_of_eq (by ring)

theorem weighted (D : Process X A Z) (hw : ∀ x y, 0 ≤ W x y)
    (hs : ∀ x y, W x y = W y x) (T : ℕ) :
    D.strain W T ≤ D.strain W 0 + ∑ t ∈ range T,
      (4 * D.access W t + 2 * total W (D.motion t)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,← add_assoc]
    exact (D.step hw hs t).trans (add_le_add_left ih _)

end Process

end QGCT.Quantum.SatNeighbor
