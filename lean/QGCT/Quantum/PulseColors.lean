module

public import QGCT.Quantum.PulseCharge

/-!
# Partitioning away directed conflicts
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

variable {J : Type} [Fintype J] {B : ℕ} {S : Finset J} {D : Finset (J × J)}

open scoped Classical

def neighbors (D : Finset (J × J)) (i : J) :=
  univ.filter fun j => (i,j) ∈ D ∨ (j,i) ∈ D

lemma total (D : Finset (J × J)) : ∑ i, (neighbors D i).card ≤ 2*D.card := by
  let E := D ∪ D.image Prod.swap
  have he (i : J) : (neighbors D i).card = (E.filter fun p => p.1 = i).card := by
    have h : (neighbors D i).image (fun j => (i,j)) = E.filter fun p => p.1 = i := by
      ext ⟨u,v⟩
      simp [neighbors,E,Prod.ext_iff]
      grind
    rw [← h,card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)]
  simp_rw [he]
  have ht : ∑ i, (E.filter fun p => p.1 = i).card = E.card := by
    simpa using sum_fiberwise E Prod.fst (fun _ => (1:ℕ))
  rw [ht]
  have h := (card_union_le D (D.image Prod.swap)).trans
    (Nat.add_le_add_left card_image_le _)
  simpa [two_mul,E] using h

theorem color (B : ℕ) (h : ∀ i ∈ S, (neighbors D i).card < B) (hb : 0 < B) :
    ∃ c : J → Fin B, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i = c j → (i,j) ∉ D := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hb⟩,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc⟩ := ih fun i hi => h _ (mem_insert_of_mem hi)
    have ht : ((neighbors D x).image c).card < (univ : Finset (Fin B)).card := by
      rw [card_univ,Fintype.card_fin]
      exact card_image_le.trans_lt (h _ (mem_insert_self _ _))
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card ht
    let c' := Function.update c x k
    have he (j) (hne : j ≠ x) (e : c' j = c' x) : ¬((x,j) ∈ D ∨ (j,x) ∈ D) := by
      intro h'
      have hk' : c j = k := by simpa [c',hne] using e
      exact hk (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩,hk'⟩)
    refine ⟨c',?_⟩
    intro i hi j hj hn e
    rcases mem_insert.mp hi with rfl|hi
    · exact fun h => he j hn.symm e.symm (Or.inl h)
    rcases mem_insert.mp hj with rfl|hj
    · exact fun h => he i hn e (Or.inr h)
    exact hc _ hi _ hj hn (by simpa [c',ne_of_mem_of_not_mem hi hx,ne_of_mem_of_not_mem hj hx] using e)

end QGCT.Quantum.Pulse
