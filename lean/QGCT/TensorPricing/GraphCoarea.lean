module

public import QGCT.TensorPricing.Graph

/-!
# A finite coarea identity

A nonnegative real-valued function on the vertices defines nested cuts.
Give each positive height its gap above the preceding height, starting
at zero. Each edge contributes its absolute height difference exactly
once when the crossing contributions are summed with these weights.
No integration or discreteness assumption on lengths is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Finset

namespace QGCT.TensorPricing.Coarea

/-- Gap between this level and its predecessor, with zero as baseline. -/
def gap (T : Finset ℝ) (t : ℝ) : ℝ :=
  t - (insert 0 (T.filter (· < t))).max' (insert_nonempty _ _)

theorem gap_pos (T : Finset ℝ) {t : ℝ} (ht : 0 < t) : 0 < gap T t := by
  apply sub_pos.mpr
  rw [Finset.max'_lt_iff]
  intro x hx
  rcases mem_insert.mp hx with h | h
  · exact h.symm ▸ ht
  · exact (mem_filter.mp h).2

/-- The gaps telescope over any finite set of positive levels. -/
theorem sum_gap (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < t) :
    ∑ t ∈ T, gap T t = (insert 0 T).max' (insert_nonempty _ _) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hmax ih =>
    have ha := hT a (mem_insert_self _ _)
    have hn : a ∉ T := fun h => (hmax a h).false
    have hm : (insert 0 (insert a T)).max' (insert_nonempty _ _) = a := by
      rw [Finset.max'_eq_iff]
      refine ⟨by simp, ?_⟩
      intro t ht
      rcases mem_insert.mp ht with ht | ht
      · exact ht.symm ▸ ha.le
      rcases mem_insert.mp ht with ht | ht
      · exact ht.le
      exact (hmax t ht).le
    have he : ∑ t ∈ T, gap (insert a T) t = ∑ t ∈ T, gap T t := by
      refine sum_congr rfl fun t ht => ?_
      simp [gap, filter_insert, (hmax t ht).not_gt]
    have htop : gap (insert a T) a = a - (insert 0 T).max' (insert_nonempty _ _) := by
      simp [gap, filter_insert, filter_true_of_mem hmax]
    rw [hm, sum_insert hn, he, ih (fun t ht => hT t (mem_insert_of_mem ht)), htop,
      sub_add_cancel]

theorem level_expansion {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) {x : ℝ}
    (hx : x = 0 ∨ x ∈ T) : ∑ t ∈ T, (if t ≤ x then gap T t else 0) = x := by
  rw [← sum_filter]
  let U := T.filter (· ≤ x)
  have he : ∑ t ∈ U, gap T t = ∑ t ∈ U, gap U t := by
    refine sum_congr rfl fun t ht => ?_
    have htx := (mem_filter.mp ht).2
    have hu : U.filter (· < t) = T.filter (· < t) := by
      ext z
      simp only [U, mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le.trans htx⟩,h.2⟩⟩
    simp only [gap, hu]
  have hn : 0 ≤ x := hx.elim (fun h => h.ge) (fun h => (hT x h).le)
  rw [he, sum_gap U (fun t ht => hT t (mem_filter.mp ht).1), Finset.max'_eq_iff]
  constructor
  · rcases hx with rfl | hx <;> simp [U, *]
  · intro t ht
    rcases mem_insert.mp ht with h | h
    · exact h.symm ▸ hn
    · exact (mem_filter.mp h).2

private theorem edge_expansion_ge {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) {x y : ℝ}
    (hx : x = 0 ∨ x ∈ T) (hy : y = 0 ∨ y ∈ T) (hxy : y ≤ x) :
    |x - y| = ∑ t ∈ T, if decide (x < t) ≠ decide (y < t) then gap T t else 0 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  calc
    x - y = (∑ t ∈ T, if t ≤ x then gap T t else 0) -
        (∑ t ∈ T, if t ≤ y then gap T t else 0) := by
      rw [level_expansion hT hx, level_expansion hT hy]
    _ = _ := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun t _ => ?_
      rcases lt_or_ge x t with h | h
      · have ht := hxy.trans_lt h
        simp [h, ht, h.not_ge, ht.not_ge]
      rcases lt_or_ge y t with hy | hy
      · simp [h, hy, h.not_gt, hy.not_ge]
      · simp [h, hy, h.not_gt, hy.not_gt]

theorem edge_expansion {T : Finset ℝ} (hT : ∀ t ∈ T, 0 < t) {x y : ℝ}
    (hx : x = 0 ∨ x ∈ T) (hy : y = 0 ∨ y ∈ T) :
    |x - y| = ∑ t ∈ T, if decide (x < t) ≠ decide (y < t) then gap T t else 0 := by
  rcases le_total y x with h | h
  · exact edge_expansion_ge hT hx hy h
  rw [abs_sub_comm, edge_expansion_ge hT hy hx h]
  exact sum_congr rfl fun t _ => by simp only [ne_comm]

variable {V : Type*} [Fintype V] (φ : V → ℝ)

/-- Distinct positive vertex heights. -/
def levels : Finset ℝ := (univ.image φ).filter (0 < ·)

/-- The lower side consists of all vertices strictly below this height. -/
def below (t : ℝ) (v : V) : Bool := decide (φ v < t)

theorem level_pos (t : ℝ) (ht : t ∈ levels φ) : 0 < t :=
  (mem_filter.mp ht).2

theorem mem_levels (hφ : ∀ v, 0 ≤ φ v) (v : V) : φ v = 0 ∨ φ v ∈ levels φ := by
  rcases (hφ v).eq_or_lt with h | h
  · exact Or.inl h.symm
  exact Or.inr (mem_filter.mpr ⟨mem_image_of_mem φ (mem_univ v), h⟩)

theorem levels_le {d : ℝ} (hφ : ∀ v, φ v ≤ d) (t : ℝ) (ht : t ∈ levels φ) :
    t ≤ d := by
  obtain ⟨v, _, rfl⟩ := mem_image.mp (mem_filter.mp ht).1
  exact hφ v

theorem total_gap (hφ : ∀ v, 0 ≤ φ v) (b : V) (hb : ∀ v, φ v ≤ φ b) :
    ∑ t ∈ levels φ, gap (levels φ) t = φ b := by
  have he := level_expansion (level_pos φ) (mem_levels φ hφ b)
  rw [← sum_filter, filter_true_of_mem (levels_le φ hb)] at he
  exact he

end QGCT.TensorPricing.Coarea

namespace QGCT.TensorPricing.Network

open Coarea

variable {V E X Y K : Type*} [Fintype E] (G : Network V E X Y K)

/-- The total weight of edges crossing a cut. -/
def capacity (w : E → ℝ) (s : V → Bool) : ℝ :=
  ∑ e with G.Cross s e, w e

/-- Weighted variation of a scalar function along the network. -/
def variation (w : E → ℝ) (φ : V → ℝ) : ℝ :=
  ∑ e, |φ (G.src e) - φ (G.dst e)| * w e

variable [Fintype V]

private theorem gate_mul (p : Prop) [Decidable p] (a b : ℝ) :
    (if p then a else 0) * b = a * (if p then b else 0) := by
  by_cases h : p <;> simp [h]

/-- Finite coarea, valid even for signed edge weights. -/
theorem coarea (w : E → ℝ) (φ : V → ℝ) (hφ : ∀ v, 0 ≤ φ v) :
    G.variation w φ =
      ∑ t ∈ levels φ, gap (levels φ) t * G.capacity w (below φ t) := by
  simp only [capacity, sum_filter, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [edge_expansion (level_pos φ) (mem_levels φ hφ (G.src e)) (mem_levels φ hφ (G.dst e)),
    sum_mul]
  refine sum_congr rfl fun t _ => ?_
  exact gate_mul (G.Cross (below φ t) e) _ _

end QGCT.TensorPricing.Network
