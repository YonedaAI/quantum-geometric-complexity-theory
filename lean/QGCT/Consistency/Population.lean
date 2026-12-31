module

public import QGCT.Consistency.Dispatch

/-!
# Counting the inputs without a removable triple

Each such input needs two dedicated gates carrying its signed
value. The second output, unless final, must also be read outside
all of these pairs. A further gate can accommodate at most two
such wires. This charges five half-gates per exceptional input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


variable {g' h' : Node n}


theorem card_args (g : Node n) : g.args.card ≤ 2 := by
  cases g with
  | flip => simp [Node.args]
  | pair t x y => simpa [Node.args] using card_insert_le x ({y} : Finset (Bit n))

theorem contacts (D : Finset (Node n)) : (D.biUnion Node.args).card ≤ 2*D.card := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun g _ => card_args g)).trans_eq (by simp [mul_comm])

theorem exceptional (hd : Essential (basis n) D f) (hp : Rich f A) (hb : B ⊆ A)
    (G H : Fin n → Node n) (h : ∀ i ∈ B, Deep D f i (G i) (H i)) :
    5*B.card ≤ 2*D.card+1 := by
  let S := B.image G ∪ B.image H
  let E := B.image (Node.out ∘ H)
  have hr (i) (hi : i ∈ B) (j) (hj : j ∈ B) (hne : i ≠ j) :=
    hp i (hb hi) j (hb hj) hne
  have hg : Set.InjOn G ↑B := by
    intro i hi j hj he
    exact of_not_not (fun hn =>
      (hr i hi j hj hn).cross.distinct (h i hi).sign (h j hj).sign (congrArg Node.out he))
  have he : Set.InjOn (Node.out ∘ H) ↑B := by
    intro i hi j hj he
    exact of_not_not (fun hn =>
      (hr i hi j hj hn).cross.distinct (h i hi).sign' (h j hj).sign' he)
  have hh : Set.InjOn H ↑B := by
    intro i hi j hj h
    exact he hi hj (congrArg Node.out h)
  have hsep : Disjoint (B.image G) (B.image H) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hj,hj'⟩ := mem_image.mp hw
    by_cases hn : i = j
    · subst j
      have hz := (h i hi).follows
      rw [hj'] at hz
      exact hd.new (h i hi).first hz
    exact (hr i hi j hj hn).cross.distinct (h i hi).sign (h j hj).sign'
      (congrArg Node.out hj'.symm)
  have hs : S ⊆ D := union_subset (image_subset_iff.mpr (fun i hi => (h i hi).first))
    (image_subset_iff.mpr (fun i hi => (h i hi).second))
  have hc : S.card = B.card+B.card := by
    unfold S
    rw [card_union_of_disjoint hsep,card_image_of_injOn hg,card_image_of_injOn hh]
  have hx : E ⊆ insert f ((D \ S).biUnion Node.args) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    change (H i).out ∈ _
    by_cases he : f = (H i).out
    · exact mem_insert.mpr (Or.inl he.symm)
    obtain ⟨g,hg,hu⟩ := hd.used (h i hi).second he
    refine mem_insert_of_mem (mem_biUnion.mpr ⟨g,mem_sdiff.mpr ⟨hg,?_⟩,hu⟩)
    intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
      by_cases hn : i = j
      · subst j
        exact hd.acyclic (h i hi).first (h i hi).second (h i hi).follows hu
      exact (hr i hi j hj hn).swap.not_arg (h j hj).sign (h i hi).sign' hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    by_cases hn : i = j
    · subst j
      exact hd.new (h i hi).second hu
    exact (hr i hi j hj hn).swap.not_arg (h j hj).sign' (h i hi).sign' hu
  have hu := (card_le_card hx).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (contacts _) _))
  have he' : E.card = B.card := card_image_of_injOn he
  have ht := card_sdiff_add_card_eq_card hs
  omega

end QGCT.Consistency.Pruning
