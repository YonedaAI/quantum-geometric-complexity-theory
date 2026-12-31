module

public import QGCT.TensorPricing.GraphRigidity

/-!
# A quantitative detour bound

At any chosen vertex the excess distance of the route through that vertex,
divided by two, controls how much every incident edge can be shortened
simultaneously. Summing the saved weighted lengths gives an explicit
lower bound on the network's excess cost.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.TensorPricing

namespace MetricInterval

variable {P : Type*} [PseudoMetricSpace P]

/-- Half the excess length of the route from `a` through `x` to `b`. -/
def excess (a b x : P) : ℝ := (dist a x + dist x b - dist a b) / 2

theorem excess_nonneg (a b x : P) : 0 ≤ excess a b x :=
  div_nonneg (sub_nonneg.mpr (dist_triangle a x b)) (by norm_num)

/-- A single endpoint-preserving contraction saves at least this much
length on every edge incident to `x`. -/
theorem exists_clamp_saving (a b x : P) :
    ∃ t : ℝ, ∀ y : P, |clamp a b t x - clamp a b t y| +
      min (dist x y) (excess a b x) ≤ dist x y := by
  let t := dist a x - excess a b x
  have ht : dist a b - dist x b ≤ t := by
    unfold t excess
    linarith [dist_triangle a x b]
  have hu : t ≤ dist x a := by
    rw [dist_comm x a]
    exact sub_le_self _ (excess_nonneg a b x)
  have he : clamp a b t x = t := by rw [clamp, min_eq_left hu, max_eq_right ht]
  refine ⟨t, fun y => ?_⟩
  let d := dist x y - min (dist x y) (excess a b x)
  have hd : 0 ≤ d := sub_nonneg.mpr (min_le_left _ _)
  have hf : dist x y - excess a b x ≤ d :=
    sub_le_sub_left (min_le_right _ _) _
  rw [he, ← le_sub_iff_add_le, abs_sub_le_iff]
  change t - clamp a b t y ≤ d ∧ clamp a b t y - t ≤ d
  constructor
  · have hl : t - d ≤ min t (dist y a) := by
      refine le_min (sub_le_self _ hd) ?_
      unfold t
      linarith [dist_triangle_right a x y, dist_comm x y, dist_comm y a]
    have hh := hl.trans (le_max_right (dist a b - dist y b) _)
    unfold clamp
    linarith
  · have hh : clamp a b t y ≤ d + t := by
      refine max_le ?_ ((min_le_left _ _).trans (le_add_of_nonneg_left hd))
      unfold t excess at *
      linarith [dist_triangle x y b]
    linarith

end MetricInterval

namespace Network

open MetricInterval

variable {V E X Y K P : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    [PseudoMetricSpace P] (G : Network V E X Y K) (p : V → P)

/-- Sum the savings over the star of a single vertex. A loop has zero
length and contributes zero. -/
def detour (w : E → ℝ) (v : V) : ℝ :=
  ∑ e with G.src e = v ∨ G.dst e = v,
    min (dist (p (G.src e)) (p (G.dst e))) (excess (p G.left) (p G.right) (p v)) * w e

omit [Fintype V] in
theorem detour_nonneg (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (v : V) :
    0 ≤ G.detour p w v :=
  sum_nonneg fun _ _ => mul_nonneg (le_min dist_nonneg (excess_nonneg _ _ _)) (hw _)

/-- The full incident savings add to any universal cut lower bound. -/
theorem weighted_detour_le (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : ℝ)
    (hq : G.CutBound w q) (v : V) :
    dist (p G.left) (p G.right) * q + G.detour p w v ≤ G.weightedLength p w := by
  obtain ⟨t, ht⟩ := exists_clamp_saving (p G.left) (p G.right) (p v)
  let p' := fun i => clamp (p G.left) (p G.right) t (p i)
  have hd : dist (p' G.left) (p' G.right) = dist (p G.left) (p G.right) := by
    simp [p', Real.dist_eq]
  have hu := G.cutBound_le_weightedLength p' w hw q hq
  rw [hd] at hu
  refine (add_le_add_left hu _).trans ?_
  unfold weightedLength detour
  rw [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [Real.dist_eq]
  by_cases he : G.src e = v ∨ G.dst e = v
  · rw [ite_eq_left he, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hw e)
    rcases he with hs | hs
    · rw [hs]
      exact ht _
    · rw [hs, abs_sub_comm, dist_comm (p (G.src e)) (p v)]
      exact ht _
  · rw [ite_eq_right he, add_zero]
    exact mul_le_mul_of_nonneg_right (clamp_lipschitz _ _ _ _ _) (hw e)

variable [Field K] [Finite Y] [DecidableEq E]

/-- Quantitative stability of the two-site lower bound. -/
theorem price_add_detour_le_cost (v : V) :
    twoSitePrice (p G.left) (p G.right) G.contract +
      G.detour p (fun e => bits (G.dim e)) v ≤ G.cost p :=
  G.weighted_detour_le p _ (fun e => bits_nonneg (G.dim e)) _
    (fun s => G.bits_rank_le_cut s) v

end Network
end QGCT.TensorPricing
