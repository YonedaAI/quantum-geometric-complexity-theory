module

public import QGCT.Masking.QuerySparseCircuit
public import QGCT.Masking.QueryWitnessCost
public import QGCT.Masking.QueryBlind
public import QGCT.Masking.QueryMinimum

/-!
# One-sided detection beyond a shared circuit budget

A small circuit class contains all sufficiently sparse tables, so it
spans every low-degree character feature. Conversely a bound on the
number of circuits controls the rank of the entire translation cloud.
These two estimates address the same direction of one-sided testing.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting
open scoped Classical

namespace Coherent.Table

open Witness

variable {n s q b k c : ℕ} {F : Finset (BooleanFunction n)}

def lowBudget (n s : ℕ) := s / (6*n) * Sparse.width n

theorem circuits_faces (hn : 16 ≤ n) (hs : 6*n ≤ s) (hq : q ≤ lowBudget n s) :
    Faces (fun f => f ∈ circuits n s) q := by
  intro S hS
  refine ⟨fun _ => false,fun f hf => (in_circuits _).mpr ?_⟩
  exact (Sparse.cost_log hn ((Nat.le_div_iff_mul_le (by omega : 0 < 6*n)).mpr
    (by simpa : 1*(6*n) ≤ s)) (hS.trans hq) hf).trans (Nat.div_mul_le_self ..)

theorem circuits_subset_prices (n s : ℕ) : circuits n s ⊆ prices n s := by
  intro f hf
  exact (in_prices f).mpr ((maximum_complexity f).trans (Nat.cast_le.mpr ((in_circuits f).mp hf)))

theorem saturated (hn : 16 ≤ n) (hs : 6*n ≤ s) (hq : q ≤ lowBudget n s)
    (hF : circuits n s ⊆ F) : (matrix F q).rank = #(masks n q) := by
  apply blocked_full
  rintro x ⟨E,hx,he⟩
  have hu := E.face_bound (circuits_faces hn hs hq) (ε := 0) le_rfl
    (fun f hf => (he f (own_cloud (hF hf))).le) x
  exact hx.not_ge (by simpa using hu)

theorem saturated_both (hn : 16 ≤ n) (hs : 6*n ≤ s) (hq : q ≤ lowBudget n s) :
    (matrix (circuits n s) q).rank = #(masks n q) ∧
    (matrix (prices n s) q).rank = #(masks n q) :=
  ⟨saturated hn hs hq Subset.rfl,saturated hn hs hq (circuits_subset_prices ..)⟩

theorem lower (hn : 16 ≤ n) (hs : 6*n ≤ s) (E : Experiment n q)
    (h : ∃ x, 0 < E.accept x) (hE : ∀ f, size f ≤ s → E.accept f = 0) :
    lowBudget n s < q := by
  by_contra! hq
  obtain ⟨x,hx⟩ := h
  have hu := E.face_bound (circuits_faces hn hs hq) (ε := 0) le_rfl
    (fun f hf => (hE f ((in_circuits _).mp hf)).le) x
  exact hx.not_ge (by simpa using hu)

theorem cloud_bound (F : Finset (BooleanFunction n)) (q : ℕ) :
    (matrix F q).rank ≤ #F * 2^n := by
  rw [matrix_rank,← span_features,Matrix.finrank_span_range_col]
  exact (features F q).rank_le_card_width.trans_eq (by rw [Fintype.card_prod,Fintype.card_coe,rows])

theorem masks_lower (hb : 2^b*q ≤ 2^n) : 2^(b*q) ≤ #(masks n q) := by
  rw [pow_mul]
  apply (blocks_choose (by positivity) hb).trans
  have hu : #(powersetCard q (univ : Finset (BitString n))) ≤ #(masks n q) := by
    apply card_le_card
    intro S hS
    exact mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp hS).2.le⟩
  simpa only [card_powersetCard,card_univ,rows] using hu

theorem rank_bound (hc : #F ≤ 2^k) (hb : 2^b*q ≤ 2^n) (hq : c+(k+n) ≤ b*q) :
    2^c * (matrix F q).rank ≤ #(masks n q) := by
  apply (Nat.mul_le_mul_left _ ((cloud_bound F q).trans (Nat.mul_le_mul_right _ hc))).trans
  rw [← pow_add,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) hq).trans (masks_lower hb)

theorem circuits_upper (hb : 2^b*q ≤ 2^n) (hq : c+(circuitBits n s+n) ≤ b*q) :
    2^c * (matrix (circuits n s) q).rank ≤ #(masks n q) :=
  rank_bound (circuits_card ..) hb hq

theorem prices_upper (hb : 2^b*q ≤ 2^n) (hq : c+(classExponent n s+n) ≤ b*q) :
    2^c * (matrix (prices n s) q).rank ≤ #(masks n q) :=
  rank_bound (prices_card ..) hb hq

end Coherent.Table

end QGCT.Masking
