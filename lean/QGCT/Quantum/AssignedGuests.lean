module

public import QGCT.Quantum.AssignedColoring

/-!
# Combining a color class with an independent subset of another

Every vertex has a designated other color in which it has at most one
neighbor. An active vertex can join that color's selection if this
neighbor is inactive. Choose a base color and then one of the two
remaining colors for the added vertices.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Triples.Layout

variable {n : ℕ} {C : Circuit signature n 1} {D : Finset (Fin n)} {A : Layout C D}

structure Palette (A : Layout C D) where
  color : ↥D → Fin 3
  other : ↥D → Fin 3
  proper : ∀ i j, j ∈ A.neighbors i → color i ≠ color j
  distinct : ∀ i, other i ≠ color i
  sparse : ∀ i, ((A.neighbors i).filter fun j => color j = other i).card ≤ 1

theorem palette (A : Layout C D) : Nonempty A.Palette := by
  obtain ⟨c,hc⟩ := A.coloring univ
  choose f hf h using A.sparse_color c
  exact ⟨⟨c,f,fun i j => hc _ (mem_univ i) _ (mem_univ j),hf,h⟩⟩

namespace Palette

variable (B : A.Palette) (S : Finset ↥D)

def guests : Finset ↥D := by
  classical
  exact S.filter fun i => ∀ j ∈ A.neighbors i, B.color j = B.other i → j ∉ S

lemma mem_guests (i : ↥D) :
    i ∈ B.guests S ↔ i ∈ S ∧ ∀ j ∈ A.neighbors i, B.color j = B.other i → j ∉ S := by
  classical
  simp [guests]

private lemma class_sum (T : Finset ↥D) (f : ↥D → Fin 3) :
    ∑ a, (T.filter fun i => f i = a).card = T.card := by
  simpa using sum_fiberwise T f (fun _ => 1 : ↥D → ℕ)

private lemma pick_color :
    ∃ a, 2*S.card+(B.guests S).card ≤ 3*(2*(S.filter fun i => B.color i = a).card +
      ((B.guests S).filter fun i => B.other i = a).card) := by
  let cost (a : Fin 3) := 2*(S.filter fun i => B.color i = a).card +
    ((B.guests S).filter fun i => B.other i = a).card
  obtain ⟨a,_,ha⟩ := exists_max_image univ cost univ_nonempty
  have h := sum_le_sum ha
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  unfold cost at h
  rw [sum_add_distrib,← mul_sum,class_sum,class_sum] at h
  exact ⟨a,h⟩

private lemma pick_extra (a : Fin 3) (T : Finset ↥D) (ha : ∀ i ∈ T, B.color i ≠ a) :
    ∃ b, T.card ≤ 2*(T.filter fun i => B.color i = b).card := by
  let U := (univ : Finset (Fin 3)).erase a
  let cost (b : Fin 3) := (T.filter fun i => B.color i = b).card
  have hu : U.card = 2 := by simp [U]
  obtain ⟨b,_,hb⟩ := exists_max_image U cost (card_pos.mp (by omega))
  have he : (∑ c ∈ U, cost c) = T.card := by
    have hz : cost a = 0 := card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
      ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    have h := sum_erase_add univ cost (mem_univ a)
    rw [hz,add_zero] at h
    exact h.trans (class_sum _ _)
  have h := sum_le_sum hb
  rw [he,sum_const,hu,smul_eq_mul] at h
  exact ⟨b,h⟩

theorem independent :
    ∃ T ⊆ S, 2*S.card+(B.guests S).card ≤ 6*T.card ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (A.pick i).set (A.pick j).set := by
  obtain ⟨a,ha⟩ := B.pick_color S
  let P := S.filter fun i => B.color i = a
  let H := (B.guests S).filter fun i => B.other i = a
  have hn (i) (hi : i ∈ H) : B.color i ≠ a :=
    fun he => B.distinct i ((mem_filter.mp hi).2.trans he.symm)
  obtain ⟨b,hb⟩ := B.pick_extra a H hn
  let Q := H.filter fun i => B.color i = b
  have hQ : Q ⊆ S := fun i hi =>
    ((B.mem_guests S i).mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  have hdis : Disjoint P Q :=
    disjoint_left.mpr fun i hi hi' => hn i (mem_filter.mp hi').1 (mem_filter.mp hi).2
  refine ⟨P ∪ Q,union_subset (filter_subset _ _) hQ,?_,?_⟩
  · rw [card_union_of_disjoint hdis]
    change 2*S.card+(B.guests S).card ≤ 3*(2*P.card+H.card) at ha
    change H.card ≤ 2*Q.card at hb
    omega
  have apart (i) (hi : i ∈ P) (j) (hj : j ∈ Q) (hne : i ≠ j) :
      Disjoint (A.pick i).set (A.pick j).set := by
    by_contra h
    have he := A.mem_neighbors.mpr ⟨hne.symm,h⟩
    obtain ⟨hg,ho⟩ := mem_filter.mp (mem_filter.mp hj).1
    exact ((B.mem_guests S j).mp hg).2 i (A.neighbor_symm he)
      ((mem_filter.mp hi).2.trans ho.symm) (mem_filter.mp hi).1
  intro i hi j hj hne
  rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
  · by_contra h
    exact B.proper i j (A.mem_neighbors.mpr ⟨hne.symm,h⟩)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  · exact apart i hi j hj hne
  · exact (apart j hj i hi hne.symm).symm
  · by_contra h
    exact B.proper i j (A.mem_neighbors.mpr ⟨hne.symm,h⟩)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end Palette
end QGCT.Quantum.Triples.Layout
