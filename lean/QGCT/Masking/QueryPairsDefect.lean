module

public import QGCT.Masking.QueryPairsObstruction

/-!
# A rank defect at the ambient input width

The n-fold product of coordinate imbalances vanishes on every
column of the two-cycle feature matrix. It remains nonzero on a
singleton table. This gives a strict defect for every q ≥ n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness Fingerprint PlaceGram Leading

variable {n q s : ℕ}

theorem defect (hn : 0 < n) (hq : n ≤ q) (F : Finset (BooleanFunction n)) :
    (Witness.gram (power n 2 q) F).rank < #(masks n q) := by
  let M := columns translates 2 q F
  obtain ⟨L,hL⟩ := expanded_linear (degree_bound hq)
  have hs : Submodule.span ℂ (Set.range M.col) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,a⟩,rfl⟩
    have he : M.col (f,a) = column q (pairTable f.val (a 0) (a 1)) := by
      funext S
      change ∏ i : Fin 2, character (translates f.val (a i)) S.val = _
      rw [Fin.prod_univ_two,column,pair_column]
    rw [SetLike.mem_coe,LinearMap.mem_ker,he,hL,pair_zero hn,mul_zero]
  have ht : LinearMap.ker L < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    have hx : column q (onePoint n) ∈ LinearMap.ker L := by rw [he]; trivial
    rw [LinearMap.mem_ker,hL,detector_one,mul_one] at hx
    exact (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) hx
  have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_lt hs ht)
  rw [Matrix.finrank_span_range_col,finrank_top,Module.finrank_pi,Fintype.card_coe] at hh
  rw [(power_realized n 2 q).rank]
  exact hh

theorem covers_circuits (hn : 16 ≤ n) (hs : 6*n ≤ s) (hq : q ≤ Table.lowBudget n s) :
    Covers (Table.circuits n s) q := by
  intro S hS
  apply (Table.in_circuits _).mpr
  exact (Sparse.cost_log hn ((Nat.le_div_iff_mul_le (by omega : 0 < 6*n)).mpr
    (by simpa : 1*(6*n) ≤ s)) (hS.trans hq)
    (by intro x hx; simp [Entropy.table,hx])).trans (Nat.div_mul_le_self ..)

def firstLoss (F : Finset (BooleanFunction n)) :=
  sInf {q | (Witness.gram (power n 2 q) F).rank < #(masks n q)}

theorem first_exact (hn : 0 < n) {F : Finset (BooleanFunction n)} (hc : Covers F (n-1)) :
    firstLoss F = n := by
  let L := {q | (Witness.gram (power n 2 q) F).rank < #(masks n q)}
  have hh : n ∈ L := defect hn le_rfl F
  have he : firstLoss F ∈ L := Nat.sInf_mem ⟨n,hh⟩
  apply (Nat.sInf_le hh).antisymm
  by_contra! hu
  have hx := full hu (ordinary_available n) (power_realized n 2 (firstLoss F)) (by decide)
    (F := F) (fun S hS => hc S (hS.trans (by omega)))
  exact (show (Witness.gram (power n 2 (firstLoss F)) F).rank < _ from he).ne hx

end Coherent.Pairs

end QGCT.Masking
