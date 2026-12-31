module

public import QGCT.Chain.Cover
public import QGCT.Chain.Lower

/-!
# An exact weighted approximation theorem for every nested binary matrix
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

variable [Fintype I]

theorem realize (h : Nested U) (hw : ∀ j, 0 ≤ w j) (e : 0 ≤ ε) :
    ∃ (s : Finset I) (A : Matrix I J ℝ), Pack w ε U s ∧ Close w ε U A ∧ A.rank ≤ s.card := by
  let t := univ.filter fun i => ε < mass w U i
  obtain ⟨s,_,hp,hc⟩ := centers (U:=U) (w:=w) e t (fun _ hi => (mem_filter.mp hi).2)
  choose b hb hi using end_row w U e
  let y (a : s) := middle U a (b a)
  let V := Submodule.span ℝ (Set.range y)
  have hv (i : I) : ∃ v ∈ V, cost w (U.row i-v) ≤ ε := by
    by_cases he : ε < mass w U i
    · obtain ⟨a,ha,hai,hii⟩ := hc i (mem_filter.mpr ⟨mem_univ _,he⟩)
      refine ⟨y ⟨a,ha⟩,Submodule.subset_span (Set.mem_range_self _),?_⟩
      exact (middle_cost h hw hai (hi a i hii)).trans (by linarith only [hb a])
    exact ⟨0,V.zero_mem,by rw [sub_zero,row_cost h]; exact le_of_not_gt he⟩
  choose z hz hd using hv
  let A : Matrix I J ℝ := .of z
  refine ⟨s,A,hp,hd,?_⟩
  have hV : Submodule.span ℝ (Set.range A.row) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i
  rw [←finrank_span_range_row]
  exact (Submodule.finrank_mono hV).trans ((finrank_range_le_card (R:=ℝ) y).trans_eq
    (Fintype.card_coe s))

theorem optimum (h : Nested U) (hw : ∀ j, 0 ≤ w j) (e : 0 ≤ ε) :
    ∃ (s : Finset I) (A : Matrix I J ℝ),
      Pack w ε U s ∧ Close w ε U A ∧ A.rank = s.card ∧
      (∀ t, Pack w ε U t → t.card ≤ s.card) ∧
      (∀ B, Close w ε U B → s.card ≤ B.rank) := by
  obtain ⟨s,A,hp,hc,hr⟩ := realize h hw e
  refine ⟨s,A,hp,hc,le_antisymm hr (rank_lower h hw hp hc),?_,?_⟩
  · exact fun t ht => (rank_lower h hw ht hc).trans hr
  exact fun B hb => rank_lower h hw hp hb

theorem criterion (h : Nested U) (hw : ∀ j, 0 ≤ w j) (e : 0 ≤ ε) (r : ℕ) :
    (∃ A, Close w ε U A ∧ A.rank ≤ r) ↔ ∀ t, Pack w ε U t → t.card ≤ r := by
  constructor
  · rintro ⟨A,hc,hr⟩ t ht
    exact (rank_lower h hw ht hc).trans hr
  obtain ⟨s,A,hp,hc,hr⟩ := realize h hw e
  exact fun hh => ⟨A,hc,hr.trans (hh s hp)⟩
end QGCT.Chain
