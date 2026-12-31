module

public import QGCT.TensorPricing.GraphOptimal

/-!
# Metric rigidity of optimal two-site networks

Any contraction of the ambient metric preserving the endpoint distance
must preserve the length of every positive-weight edge in an optimum.
A family of real-valued contractions then forces each nontrivial edge
onto the metric interval between the two endpoints, with its two endpoints
in the correct order up to reversal. The metric space need not be geodesic.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.TensorPricing

namespace MetricInterval

variable {P : Type*} [PseudoMetricSpace P]

/-- Clamp a constant to the lower and upper bounds for a scalar map
fixing the endpoint distances. -/
def clamp (a b : P) (t : ℝ) (z : P) : ℝ :=
  max (dist a b - dist z b) (min t (dist z a))

@[simp] theorem clamp_left (a b : P) (t : ℝ) : clamp a b t a = 0 := by
  rw [clamp, dist_self, sub_self, max_eq_left (min_le_right _ _)]

@[simp] theorem clamp_right (a b : P) (t : ℝ) : clamp a b t b = dist a b := by
  rw [clamp, dist_self, dist_comm b a, sub_zero, max_eq_left (min_le_right _ _)]

theorem clamp_lipschitz (a b : P) (t : ℝ) (x y : P) :
    |clamp a b t x - clamp a b t y| ≤ dist x y := by
  unfold clamp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_left]
    exact (abs_dist_sub_le y x b).trans_eq (dist_comm y x)
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (abs_dist_sub_le x y a))
    simp

/-- At any point off the metric interval some clamp strictly shortens
every positive-length incident edge simultaneously. -/
theorem exists_strict_clamp {a b x : P} (hx : dist a b < dist a x + dist x b) :
    ∃ t : ℝ, ∀ y : P, 0 < dist x y → |clamp a b t x - clamp a b t y| < dist x y := by
  rw [dist_comm a x] at hx
  obtain ⟨t, hlow, hhigh⟩ := exists_between (sub_lt_iff_lt_add.mpr hx)
  refine ⟨t, fun y hy => ?_⟩
  have h₁ := dist_triangle x y a
  have h₂ := dist_triangle x y b
  have he : clamp a b t x = t := by
    rw [clamp, min_eq_left hhigh.le, max_eq_right hlow.le]
  rw [he, abs_sub_lt_iff]
  constructor
  · have hl : t - dist x y < min t (dist y a) := lt_min (by linarith) (by linarith)
    have := hl.trans_le (le_max_right (dist a b - dist y b) _)
    unfold clamp
    linarith
  · have hu : clamp a b t y < t + dist x y :=
      max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
    linarith

/-- A point detected as tight by the entire family is on the metric interval. -/
theorem mem_of_clamp_tight {a b x y : P} (hd : 0 < dist x y)
    (he : ∀ t, |clamp a b t x - clamp a b t y| = dist x y) :
    dist a x + dist x b = dist a b := by
  refine (dist_triangle a x b).eq_or_lt.elim Eq.symm ?_
  intro hx
  obtain ⟨t, ht⟩ := exists_strict_clamp hx
  exact False.elim ((ht y hd).ne (he t))

/-- The edge can be traversed in some direction with no metric detour. -/
def OnRoute (a b x y : P) : Prop :=
  dist a x + dist x y + dist y b = dist a b ∨
    dist a y + dist y x + dist x b = dist a b

theorem onRoute_of_clamp_tight {a b x y : P} (hd : 0 < dist x y)
    (he : ∀ t, |clamp a b t x - clamp a b t y| = dist x y) :
    OnRoute a b x y := by
  have hx := mem_of_clamp_tight hd he
  have hy : dist a y + dist y b = dist a b :=
    mem_of_clamp_tight (x := y) (y := x) (by rwa [dist_comm]) (fun t =>
      by rw [abs_sub_comm, he, dist_comm])
  have hr := he 0
  rw [clamp, clamp, min_eq_left dist_nonneg, min_eq_left dist_nonneg,
    max_eq_left (by linarith [dist_nonneg (x := a) (y := x)]),
    max_eq_left (by linarith [dist_nonneg (x := a) (y := y)])] at hr
  rcases le_total (dist a x) (dist a y) with h | h
  · rw [abs_of_nonpos (by linarith)] at hr
    exact Or.inl (by linarith)
  · rw [abs_of_nonneg (by linarith)] at hr
    right
    rw [dist_comm y x]
    linarith

end MetricInterval

namespace Network

open MetricInterval

variable {V E X Y K P : Type*} [Fintype V] [Fintype E] [PseudoMetricSpace P]
    (G : Network V E X Y K) (p : V → P)

/-- Every nonexpanding placement preserving terminal separation also
preserves each positive-weight edge of a network attaining its bound. -/
theorem edge_tight_of_optimal {Q : Type*} [PseudoMetricSpace Q]
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : ℝ) (hq : G.CutBound w q)
    (he : G.weightedLength p w = dist (p G.left) (p G.right) * q)
    (p' : V → Q) (hl : ∀ u v, dist (p' u) (p' v) ≤ dist (p u) (p v))
    (hd : dist (p' G.left) (p' G.right) = dist (p G.left) (p G.right))
    (e : E) (hw' : 0 < w e) :
    dist (p' (G.src e)) (p' (G.dst e)) = dist (p (G.src e)) (p (G.dst e)) := by
  have hle (i : E) (_ : i ∈ univ) :
      dist (p' (G.src i)) (p' (G.dst i)) * w i ≤ dist (p (G.src i)) (p (G.dst i)) * w i :=
    mul_le_mul_of_nonneg_right (hl _ _) (hw i)
  have hu := G.cutBound_le_weightedLength p' w hw q hq
  rw [hd, ← he] at hu
  have ht : G.weightedLength p' w = G.weightedLength p w := (sum_le_sum hle).antisymm hu
  exact mul_right_cancel₀ hw'.ne' ((sum_eq_sum_iff_of_le hle).mp ht e (mem_univ e))

/-- A shortest metric route through each nontrivial edge is necessary
for equality, even without a graph embedded in a vector space. -/
theorem onRoute_of_optimal (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : ℝ) (hq : G.CutBound w q)
    (he : G.weightedLength p w = dist (p G.left) (p G.right) * q)
    (e : E) (hw' : 0 < w e) (hd : 0 < dist (p (G.src e)) (p (G.dst e))) :
    OnRoute (p G.left) (p G.right) (p (G.src e)) (p (G.dst e)) := by
  refine onRoute_of_clamp_tight hd (fun t => ?_)
  let p' := fun v => clamp (p G.left) (p G.right) t (p v)
  have hl (u v : V) : dist (p' u) (p' v) ≤ dist (p u) (p v) := by
    rw [Real.dist_eq]
    exact clamp_lipschitz _ _ _ _ _
  have ht : dist (p' G.left) (p' G.right) = dist (p G.left) (p G.right) := by
    simp [p', Real.dist_eq]
  exact G.edge_tight_of_optimal p w hw q hq he p' hl ht e hw'

variable [Field K] [Finite Y] [DecidableEq E]

/-- In an optimal logarithmic-cost realization, the two sites of each
nontrivial wire occur in order along the metric interval. -/
theorem onRoute_of_cost_eq_price
    (he : G.cost p = twoSitePrice (p G.left) (p G.right) G.contract)
    (e : E) (hw : 1 < G.dim e) (hd : 0 < dist (p (G.src e)) (p (G.dst e))) :
    OnRoute (p G.left) (p G.right) (p (G.src e)) (p (G.dst e)) :=
  G.onRoute_of_optimal p (fun e => bits (G.dim e)) (fun _ => bits_nonneg _)
    (bits G.contract.rank) (fun s => G.bits_rank_le_cut s) he e (bits_pos hw) hd

end Network
end QGCT.TensorPricing
