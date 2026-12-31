module

public import QGCT.TensorPricing.GraphCoarea

/-!
# Lower bounds on total weighted length

Positions lie in any pseudometric space. The scalar height of a vertex is
its distance from the left endpoint, truncated at the distance between
the endpoints. Every positive level separates the two marked vertices.

Equality holds exactly when every such level has the required capacity
and each positive-weight edge realizes the full change of height.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.TensorPricing.Network

open Coarea

variable {V E X Y K P : Type*} [PseudoMetricSpace P]
    (G : Network V E X Y K) (p : V → P)

/-- Distance from the left vertex, clipped at the target separation. -/
def height (v : V) : ℝ :=
  min (dist (p v) (p G.left)) (dist (p G.left) (p G.right))

@[simp] theorem height_left : G.height p G.left = 0 := by
  simp [height]

@[simp] theorem height_right : G.height p G.right = dist (p G.left) (p G.right) := by
  simp [height, dist_comm (p G.right) (p G.left)]

theorem height_nonneg (v : V) : 0 ≤ G.height p v :=
  le_min dist_nonneg dist_nonneg

theorem height_le (v : V) : G.height p v ≤ dist (p G.left) (p G.right) :=
  min_le_right _ _

theorem height_lipschitz (v u : V) :
    |G.height p v - G.height p u| ≤ dist (p v) (p u) := by
  have h := abs_sub_le_iff.mp (abs_dist_sub_le (p v) (p u) (p G.left))
  have hp : 0 ≤ dist (p v) (p u) := dist_nonneg
  rw [abs_sub_le_iff]
  unfold height
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

variable [Fintype V]

theorem height_total_gap :
    ∑ t ∈ levels (G.height p), gap (levels (G.height p)) t = dist (p G.left) (p G.right) := by
  have he := total_gap (G.height p) (G.height_nonneg p) G.right
    (fun v => (G.height_le p v).trans_eq (G.height_right p).symm)
  exact he.trans (G.height_right p)

theorem height_separates {t : ℝ} (ht : t ∈ levels (G.height p)) :
    below (G.height p) t G.left = true ∧ below (G.height p) t G.right ≠ true := by
  constructor
  · exact decide_eq_true (by rw [G.height_left]; exact level_pos _ t ht)
  · intro he
    have hl := of_decide_eq_true he
    rw [G.height_right] at hl
    exact hl.not_ge (levels_le _ (G.height_le p) t ht)

variable [Fintype E]

/-- Length times weight, summed over all edges including parallel edges. -/
def weightedLength (w : E → ℝ) : ℝ :=
  ∑ e, dist (p (G.src e)) (p (G.dst e)) * w e

/-- The logarithmic cost allows arbitrary positive integer dimensions. -/
def cost : ℝ := G.weightedLength p (fun e => bits (G.dim e))

omit [Fintype V] in
theorem variation_le_weightedLength (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    G.variation w (G.height p) ≤ G.weightedLength p w :=
  sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (G.height_lipschitz p _ _) (hw e)

/-- Every separating cut has weight at least `q`. -/
def CutBound (w : E → ℝ) (q : ℝ) : Prop :=
  ∀ s : V → Bool, s G.left = true → s G.right ≠ true → q ≤ G.capacity w s

theorem cutBound_le_variation (w : E → ℝ) (q : ℝ) (hq : G.CutBound w q) :
    dist (p G.left) (p G.right) * q ≤ G.variation w (G.height p) := by
  rw [G.coarea w _ (G.height_nonneg p), ← G.height_total_gap p, sum_mul]
  refine sum_le_sum fun t ht => ?_
  have hs := G.height_separates p ht
  exact mul_le_mul_of_nonneg_left (hq _ hs.1 hs.2) (gap_pos _ (level_pos _ t ht)).le

/-- The cut bound controls total weighted length for any placement,
including arbitrary auxiliary sites and repeated positions. -/
theorem cutBound_le_weightedLength (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : ℝ)
    (hq : G.CutBound w q) :
    dist (p G.left) (p G.right) * q ≤ G.weightedLength p w :=
  (G.cutBound_le_variation p w q hq).trans (G.variation_le_weightedLength p w hw)

omit [Fintype V] in
theorem variation_eq_weightedLength_iff (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    G.variation w (G.height p) = G.weightedLength p w ↔
      ∀ e, 0 < w e →
        |G.height p (G.src e) - G.height p (G.dst e)| = dist (p (G.src e)) (p (G.dst e)) := by
  unfold variation weightedLength
  rw [sum_eq_sum_iff_of_le (fun e _ =>
    mul_le_mul_of_nonneg_right (G.height_lipschitz p (G.src e) (G.dst e)) (hw e))]
  constructor
  · intro h e he
    exact mul_right_cancel₀ he.ne' (h e (mem_univ e))
  · intro h e _
    rcases (hw e).eq_or_lt with hz | hp
    · rw [← hz, mul_zero, mul_zero]
    · rw [h e hp]

theorem cutBound_eq_variation_iff (w : E → ℝ) (q : ℝ) (hq : G.CutBound w q) :
    dist (p G.left) (p G.right) * q = G.variation w (G.height p) ↔
      ∀ t ∈ levels (G.height p), q = G.capacity w (below (G.height p) t) := by
  rw [G.coarea w _ (G.height_nonneg p), ← G.height_total_gap p, sum_mul]
  have h (t : ℝ) (ht : t ∈ levels (G.height p)) :
      gap (levels (G.height p)) t * q ≤
        gap (levels (G.height p)) t * G.capacity w (below (G.height p) t) := by
    have hs := G.height_separates p ht
    exact mul_le_mul_of_nonneg_left (hq _ hs.1 hs.2) (gap_pos _ (level_pos _ t ht)).le
  rw [sum_eq_sum_iff_of_le h]
  exact forall_congr' fun t => forall_congr' fun ht =>
    mul_right_inj' (gap_pos _ (level_pos _ t ht)).ne'

/-- Exact equality criterion for the weighted bound. -/
theorem weightedLength_eq_iff (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (q : ℝ)
    (hq : G.CutBound w q) :
    G.weightedLength p w = dist (p G.left) (p G.right) * q ↔
      (∀ t ∈ levels (G.height p), q = G.capacity w (below (G.height p) t)) ∧
      (∀ e, 0 < w e →
        |G.height p (G.src e) - G.height p (G.dst e)| = dist (p (G.src e)) (p (G.dst e))) := by
  rw [← G.cutBound_eq_variation_iff p w q hq, ← G.variation_eq_weightedLength_iff p w hw]
  have h₁ := G.cutBound_le_variation p w q hq
  have h₂ := G.variation_le_weightedLength p w hw
  exact ⟨fun h => ⟨h₁.antisymm (h₂.trans_eq h), h₂.antisymm (h.trans_le h₁)⟩,
    fun h => (h.1.trans h.2).symm⟩

variable [Field K] [Finite Y] [DecidableEq E]

/-- Every local contraction on a finite graph pays the two-site rank price. -/
theorem price_le_cost :
    twoSitePrice (p G.left) (p G.right) G.contract ≤ G.cost p :=
  G.cutBound_le_weightedLength p _ (fun e => bits_nonneg (G.dim e)) _
    (fun s => G.bits_rank_le_cut s)

/-- Complete equality test. Every distance layer must be tight, and a
wire of dimension greater than one must use its full length radially. -/
theorem cost_eq_price_iff :
    G.cost p = twoSitePrice (p G.left) (p G.right) G.contract ↔
      (∀ t ∈ levels (G.height p), bits G.contract.rank =
        G.capacity (fun e => bits (G.dim e)) (below (G.height p) t)) ∧
      (∀ e, 1 < G.dim e →
        |G.height p (G.src e) - G.height p (G.dst e)| = dist (p (G.src e)) (p (G.dst e))) := by
  have h : ∀ e, 0 < bits (G.dim e) ↔ 1 < G.dim e := by
    intro e
    have hp := G.positive e
    refine ⟨fun h => ?_, bits_pos⟩
    by_contra! hle
    rw [show G.dim e = 1 by omega, bits_one] at h
    exact (lt_irrefl _ h)
  unfold cost twoSitePrice
  rw [G.weightedLength_eq_iff p _ (fun e => bits_nonneg (G.dim e)) _
    (fun s => G.bits_rank_le_cut s)]
  simp only [h]

end QGCT.TensorPricing.Network
