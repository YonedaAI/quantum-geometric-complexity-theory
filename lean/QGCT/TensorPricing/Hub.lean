module

public import QGCT.TensorPricing.Euclidean

/-!
# The cost of routing through a common vertex

Each branch can contain an arbitrary graph. Edges between different
branches must be incident to the same vertex, whose position is free.
This includes stars, subdivisions and branches with internal cycles.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (log)

namespace QGCT.TensorPricing

namespace Web
open Rounding

variable {P V E K : Type*} [PseudoMetricSpace P] {r : ℕ} {W : Web V E K r}

def Hub (W : Web V E K r) (z : V) : Prop :=
  ∃ c, W.Separates c ∧ ∀ e, c (W.src e) = c (W.dst e) ∨ W.src e = z ∨ W.dst e = z

def branch (W : Web V E K r) (p : V → P) (c : V → Fin 3) (z v : V) : Signal :=
  fun i => if c v = i then min (dist (p v) (p z)) (dist (p (W.mark i)) (p z)) else 0

variable {p : V → P} {c : V → Fin 3} {z v w : V}

theorem branch_nonneg (i : Fin 3) : 0 ≤ W.branch p c z v i := by
  unfold branch
  split
  · exact le_min dist_nonneg dist_nonneg
  exact le_rfl

theorem branch_eq (W : Web V E K r) (p : V → P) (c : V → Fin 3) (z v : V) :
    span (W.branch p c z v) (W.branch p c z z) ≤ dist (p v) (p z) := by
  have h₀ (i : Fin 3) : W.branch p c z z i = 0 := by
    simp [branch]
  rw [span,sum_eq_single (c v)]
  · rw [h₀,sub_zero,abs_of_nonneg (branch_nonneg _)]
    simp [branch]
  · intro i _ hi
    rw [h₀]; simp [branch,hi.symm]
  simp

theorem branch_edge (W : Web V E K r) (p : V → P) (h : c v = c w ∨ v = z ∨ w = z) :
    span (W.branch p c z v) (W.branch p c z w) ≤ dist (p v) (p w) := by
  rcases h with h|rfl|rfl
  · rw [span,sum_eq_single (c v)]
    · simp only [branch,h,ite_true]
      exact (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (abs_dist_sub_le _ _ _) (by simp [dist_nonneg]))
    · intro i _ hi
      simp [branch,hi.symm,← h]
    simp
  · rw [dist_comm]
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => abs_sub_comm _ _)) (W.branch_eq _ _ _ _)
  exact W.branch_eq _ _ _ _

variable [Fintype V] [Fintype E] [DecidableEq E] [Field K] {A : Sites P}

theorem Diagonal.hub_lower (h : W.Diagonal) (hr : 0 < r) (hp : W.Placed A p)
    (hz : W.Hub z) : (∑ i, dist (p z) (A.site i))*log r ≤ W.charge p := by
  obtain ⟨c,hc,he⟩ := hz
  have hb (i) : W.branch p c z (W.mark i) i = dist (p z) (A.site i) := by
    simp [branch,hc i,hp i,dist_comm]
  apply le_trans (b := W.energy (W.branch p c z))
  · rw [sum_mul,W.energy_eq]
    refine sum_le_sum fun i _ => ?_
    rw [← hb i]
    apply h.scalar hr hp.injective (fun v => W.branch p c z v i) i (fun _ => branch_nonneg i)
    · intro v
      rw [hb i]
      unfold branch
      split
      · rw [hp i, dist_comm (A.site i)]
        exact min_le_right _ _
      exact dist_nonneg
    · intro j hij
      simp [branch,hc j,hij.symm]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right
    (W.branch_edge p (he e)) (Real.log_natCast_nonneg _)

end Web

namespace Sites
open Triangle
open Filter

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] (T : Sites P)
    (K : Type*) [Field K]

theorem eventually_below_hubs :
    ∀ᶠ r : ℕ in atTop, ∃ a ∈ T.networkCosts K r,
      ∀ z : P, a < (∑ i, dist z (T.site i))*log r := by
  have hT := T.half_pos
  have hL := inv_pos.mpr T.inverseSum_pos
  let ε := T.inverseSum⁻¹ / (2*T.half)
  have he : 0 < ε := by unfold ε; positivity
  filter_upwards [Spheres.small_bonds K he, eventually_gt_atTop 1] with r hs hr
  obtain ⟨q,hq,hc⟩ := hs
  have hl : 0 < log r := Real.log_pos (by exact_mod_cast hr)
  refine ⟨_,T.equal_bonds (by omega) hq,fun z => ?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (T.euclidean_gap z) hl.le)
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hc (by positivity : 0 < 2*T.half))
  unfold ε
  field_simp

theorem eventually_beats_every_hub :
    ∀ᶠ r : ℕ in atTop, ∃ a ∈ T.networkCosts K r, ∀ {V E : Type} [Fintype V] [Fintype E]
      [DecidableEq E] (W : Web V E K r) (p : V → P) (z : V),
        W.Diagonal → W.Placed T p → W.Hub z → a < W.charge p := by
  filter_upwards [T.eventually_below_hubs K, eventually_gt_atTop 0] with r hs hr
  obtain ⟨a,ha,h⟩ := hs
  refine ⟨a,ha,?_⟩
  intro V E hv he hd W p z hw hp hz
  exact (h (p z)).trans_le (hw.hub_lower hr hp hz)

end Sites
end QGCT.TensorPricing
