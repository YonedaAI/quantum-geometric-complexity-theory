module

public import QGCT.Cycles.LineLower
public import QGCT.Cycles.LineUpper

/-!
# An ordered grid in an arbitrary pseudometric ambient space

Two extra points at ordinals 0 and n+1 carry the boundary vectors.
These points can coincide with the first and last ports. Distances
between auxiliary vertices are unrestricted.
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

variable {V E P : Type*} [PseudoMetricSpace P] (p : ℕ → P) (g : ℕ → ℝ)

/-- Only the n+2 grid points are required to form an isometric line. -/
def Grid (n : ℕ) := ∀ i j : ℕ, i ≤ n+1 → j ≤ n+1 → dist (p i) (p j) = |g i-g j|

def stationIndex : Station n → ℕ
  | .inl false => 0
  | .inl true => n+1
  | .inr i => n-i.val

theorem stationIndex_le (i : Station n) : stationIndex i ≤ n+1 := by
  rcases i with b|i
  · cases b <;> simp [stationIndex]
  simp only [stationIndex];omega

theorem station_eq (i : Station n) : g (stationIndex i) = position g i := by
  rcases i with b|i
  · cases b <;> rfl
  rfl

omit [PseudoMetricSpace P] in
theorem station_port (F : List Bool → K) (i : Fin n) :
    (p ∘ stationIndex) ((train F n).port i) = p (i.val+1) := by
  change p (n-i.rev.val) = _
  rw [Fin.val_rev]
  congr 1
  omega

theorem train_grid (hg : Monotone g) (h : Grid p g n) (η : Rate) (F : List Bool → K) :
    (train F n).cost η (p ∘ stationIndex) = weighted g η F n := by
  rw [← train_cost g hg]
  unfold Diagram.cost Network.weightedLength
  refine sum_congr rfl (fun e _ => ?_)
  simp only [Function.comp_apply,h _ _ (stationIndex_le _) (stationIndex_le _),
    station_eq,Real.dist_eq]

theorem Diagram.grid_lower [Fintype V] [Fintype E] [DecidableEq E]
    (G : Diagram V E K n) (a : V → P) (hp : ∀ i, a (G.port i) = p (i.val+1))
    (hg : Monotone g) (h : Grid p g n) (η : Rate) (hf : G.realizes F) :
    weighted g η F n ≤ G.cost η a := by
  refine G.projection_lower g (fun v => dist (a v) (p 0) + g 0) η a hg ?_ ?_ hf
  · intro i
    dsimp only
    rw [hp,h (i.val+1) 0 (by omega) (by omega),abs_of_nonneg
      (sub_nonneg.mpr (hg (Nat.zero_le _))),sub_add_cancel]
  intro e
  rw [add_sub_add_right_eq_sub]
  exact abs_dist_sub_le _ _ _


end Line

end QGCT.Cycles
