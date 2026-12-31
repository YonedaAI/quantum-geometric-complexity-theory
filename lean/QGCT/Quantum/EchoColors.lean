module

public import QGCT.Quantum.EchoBall

/-!
# A bounded partition into disjoint families of balls
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V I : Type} [Fintype I]
    {u v w : V} {i j : I} {r s t h d : ℕ}
    {A B : Finset V} {S T : Finset I}

open scoped Classical

namespace Venue

variable (G : Venue V d) {L : I → V}

def overlaps (L : I → V) (r : ℕ) (i : I) :=
  univ.filter fun j => ¬Disjoint (G.ball (L i) r) (G.ball (L j) r)

lemma overlap_card (hi : Function.Injective L) (r : ℕ) (i : I) :
    (G.overlaps L r i).card ≤ d^r*d^r := by
  have h : (G.overlaps L r i).card ≤ ((G.ball (L i) r).biUnion fun v => G.ball v r).card := by
    apply card_le_card_of_injOn L _ hi.injOn
    intro j hj
    obtain ⟨v,hv,h'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨v,hv,G.reverse h'⟩
  apply (h.trans card_biUnion_le).trans
  have hs := sum_le_sum (s:=G.ball (L i) r) fun v _ => G.card_bound v r
  rw [sum_const,smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ (G.card_bound _ _))

def palette (d r : ℕ) := d^r*d^r+1

theorem colors (hi : Function.Injective L) (r : ℕ) (S : Finset I) :
    ∃ f : I → Fin (palette d r), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i = f j →
      Disjoint (G.ball (L i) r) (G.ball (L j) r) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,by unfold palette;omega⟩,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨f,hf⟩ := ih
    have ht : ((G.overlaps L r x).image f).card < (univ : Finset (Fin (palette d r))).card := by
      rw [card_univ,Fintype.card_fin]
      exact Nat.lt_succ_of_le (card_image_le.trans (G.overlap_card hi _ _))
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card ht
    let f' := Function.update f x c
    have ne (j) (hj : j ≠ x) (he : f' j = f' x) :
        Disjoint (G.ball (L x) r) (G.ball (L j) r) := by
      by_contra hn
      have he' : f j = c := by simpa [f',hj] using he
      exact hc (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩,he'⟩)
    refine ⟨f',?_⟩
    intro i hi j hj hij he
    rcases mem_insert.mp hi with rfl|hi
    · exact ne _ hij.symm he.symm
    rcases mem_insert.mp hj with rfl|hj
    · exact (ne _ hij he).symm
    exact hf i hi j hj hij (by simpa [f',ne_of_mem_of_not_mem hi hx,ne_of_mem_of_not_mem hj hx] using he)

end Venue

end QGCT.Quantum.Echo
