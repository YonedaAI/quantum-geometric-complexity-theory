module

public import QGCT.Cycles.LineRamp

/-!
# Simultaneous lower bounds for every ordered finite line layout

The ports admit a nonexpanding real coordinate taking the prescribed
values. No constraint is imposed on the degree, shape, or number of
auxiliary vertices.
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

namespace Diagram
open Coarea (levels below)

variable {V E P : Type*} [PseudoMetricSpace P] (G : Diagram V E K n)
  (g : ℕ → ℝ) (a : V → ℝ)

/-- The external bit at ordinal i is located at coordinate g(i+1). -/
def aligned := ∀ i, a (G.port i) = g (i.val+1)

omit [Field K] in
theorem respects_level (hg : Monotone g) (ha : G.aligned g a) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ gap g k) : G.respects (below (ramp g k ∘ a) t) k := by
  intro i
  simp only [below,Function.comp_apply,ha i,decide_eq_true_eq]
  by_cases h : i.val < k
  · rw [ramp_start g hg (hg h)]
    exact iff_of_true ht h
  rw [ramp_end g hg (hg (show k+1 ≤ i.val+1 by omega))]
  exact iff_of_false (not_lt_of_ge hu) h

variable [Fintype V] [Fintype E] [DecidableEq E] (η : Rate)

theorem interval (hg : Monotone g) (ha : G.aligned g a) (h : G.realizes F) (hk : k < n) :
    gap g k * η.pay (slice F k (n-k)).rank ≤
      G.graph.variation (fun e => η.pay (G.dim e)) (ramp g k ∘ a) := by
  let φ := ramp g k ∘ a
  have hφ : ∀ v, 0 ≤ φ v := fun v => ramp_nonneg g hg k (a v)
  have hm : ∀ v, φ v ≤ gap g k := fun v => ramp_le g hg k (a v)
  have hmax : φ (G.port ⟨k,hk⟩) = gap g k := by
    rw [show φ _ = ramp _ _ (a (G.port ⟨k,hk⟩)) from rfl,ha]
    exact ramp_end g hg le_rfl
  have heq := (Coarea.total_gap φ hφ _ (fun v => (hm v).trans_eq hmax.symm)).trans hmax
  rw [G.graph.coarea _ φ hφ,← heq,sum_mul]
  refine sum_le_sum fun t ht => ?_
  have ht0 := Coarea.level_pos φ t ht
  have hs := G.respects_level g a hg ha ht0 (Coarea.levels_le φ hm t ht)
  exact mul_le_mul_of_nonneg_left
    (η.bound _ G.dim G.positive (G.cut _ h hk.le hs)) (Coarea.gap_pos _ ht0).le

theorem projection_lower (p : V → P) (hg : Monotone g) (ha : G.aligned g a)
    (ha' : ∀ e, |a (G.src e) - a (G.dst e)| ≤ dist (p (G.src e)) (p (G.dst e)))
    (h : G.realizes F) : weighted g η F n ≤ G.cost η p := by
  rw [weighted_tail]
  refine (sum_le_sum fun k hk => G.interval g a η hg ha h (mem_range.mp hk)).trans ?_
  simp only [Network.variation,Function.comp_apply,cost,Network.weightedLength]
  rw [sum_comm]
  refine sum_le_sum fun e _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_abs_ramp g hg n _ _).trans (ha' e)) (η.nonneg _)

theorem weighted_lower (hg : Monotone g) (ha : G.aligned g a) (h : G.realizes F) :
    weighted g η F n ≤ G.cost η a :=
  G.projection_lower g a η a hg ha (fun _ => (Real.dist_eq ..).symm.le) h

theorem lower (ha : G.placed a) (h : G.realizes F) : price η F n ≤ G.cost η a := by
  rw [← weighted_unit]
  exact G.weighted_lower _ a η (fun _ _ h => Nat.cast_le.mpr h)
    (fun i => by simp [ha i]) h

end Diagram


end Line

end QGCT.Cycles
