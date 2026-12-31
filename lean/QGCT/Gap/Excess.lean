module

public import QGCT.Gap.Boundary

/-!
# Three boundary gates force two units of excess fanout

Among signals live at a fixed selector, there is just one live input.
Every other live signal uses a live predecessor. Three distinct nonlive
gates also require a live predecessor, so live signals have at least two
more uses than their cardinality.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Finset

variable {P : Network} {i : Vertex} {x : Bit}

def active (P : Network) (i : Vertex) : Vertices := P.all.filter (Live i)

@[simp] theorem mem_active : x ∈ active P i ↔ x ∈ P.all ∧ Live i x := mem_filter

def Exit (P : Network) (i : Vertex) (z : Bit) : Prop :=
  z ∈ P.gates ∧ ¬ Live i z ∧ ∃ x ∈ P.args z, Live i x

theorem Boundary.exit {j : Vertex} {d : Bit} (h : Boundary P j d) (he : Edge j i) :
    Exit P i d := ⟨h.1,h.2.1 i he,h.neighbor he⟩

theorem exit_excess (D : Vertices) (hD : ∀ z ∈ D, Exit P i z) :
    D.card ≤ 1 + ∑ x ∈ active P i, P.excess x := by
  let U := active P i
  let A := U.erase (input i)
  have he (z : Bit) (hz : z ∈ A ∪ D) : z ∈ P.gates ∧ ∃ u ∈ P.args z, Live i u := by
    rcases mem_union.mp hz with ha | hd
    · obtain ⟨hn,hu⟩ := mem_erase.mp ha
      obtain ⟨hw,hl⟩ := mem_active.mp hu
      have hg := (P.mem_all.mp hw).resolve_left (fun hi => hn ((live_origin P i).input _ hi hl))
      exact ⟨hg,(live_origin P i).gate _ hg hl⟩
    exact ⟨(hD _ hd).1,(hD _ hd).2.2⟩
  have hd : Disjoint A D := by
    apply disjoint_left.mpr
    intro z ha hz
    exact (hD z hz).2.1 (mem_active.mp (mem_erase.mp ha).2).2
  have hl : (A ∪ D).card ≤ ∑ x ∈ U, P.degree x := by
    rw [P.sum_degrees]
    apply le_trans _ (sum_le_sum_of_subset (f := fun z => (U ∩ P.args z).card)
      (show A ∪ D ⊆ P.gates from fun z hz => (he z hz).1))
    have hs (z : Bit) (hz : z ∈ A ∪ D) : 1 ≤ (U ∩ P.args z).card := by
      obtain ⟨hg,x,hx,hu⟩ := he _ hz
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_active.mpr ⟨P.source hg hx,hu⟩,hx⟩⟩
    simpa using sum_le_sum hs
  have hh : input i ∈ U := mem_active.mpr ⟨P.inp (input_vertex i),input_live i⟩
  have hc : A.card = U.card - 1 := card_erase_of_mem hh
  rw [card_union_of_disjoint hd, hc] at hl
  have hu (x : Bit) (_ : x ∈ U) : P.degree x ≤ P.excess x + 1 := by
    unfold Net.excess
    omega
  have hm := sum_le_sum hu
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at hm
  change D.card ≤ 1 + ∑ x ∈ U, P.excess x
  omega

theorem selector_excess (ht : P.Trimmed seven) (hk : P.gates.card ≤ 9) :
    2 ≤ ∑ x ∈ active P 3, P.excess x := by
  have he := marked_exact ht hk
  obtain ⟨a,ha⟩ := boundary_exists (i := 1) ht (by rw [he]; decide)
  obtain ⟨b,hb⟩ := boundary_exists (i := 2) ht (by rw [he]; decide)
  obtain ⟨c,hc⟩ := boundary_exists (i := 6) ht (by rw [he]; decide)
  have hab : a ≠ b := by intro h; subst b; exact (by decide : (1 : Vertex) ≠ 2) (ha.unique ht hb)
  have hac : a ≠ c := by intro h; subst c; exact (by decide : (1 : Vertex) ≠ 6) (ha.unique ht hc)
  have hbc : b ≠ c := by intro h; subst c; exact (by decide : (2 : Vertex) ≠ 6) (hb.unique ht hc)
  obtain ⟨h₁,h₂,h₃,_⟩ := degree_three
  have hh (x : Bit) (hx : x ∈ ({a,b,c} : Vertices)) : Exit P 3 x := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha.exit h₁
    · exact hb.exit h₂
    · exact hc.exit h₃
  have hu := exit_excess _ hh
  rw [card_insert_of_notMem (by simp [hab,hac]),card_pair hbc] at hu
  omega

end QGCT.Gap
