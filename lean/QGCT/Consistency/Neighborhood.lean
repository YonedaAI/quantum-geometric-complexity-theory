module

public import QGCT.Consistency.Population

/-!
# The bounded overlap of removable triples

A gate can belong to a triple only for inputs encountered within
two steps backwards. These are at most six primaries, irrespective
of fan-out. We also charge the interval of coordinates excluded
by any requested spatial separation.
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


def parents (D : Finset (Node n)) (g : Node n) := D.filter fun h => h.out ∈ g.args

def ancestry (D : Finset (Node n)) (g : Node n) :=
  g.args ∪ (parents D g).biUnion Node.args

theorem ancestry_le (hd : Essential (basis n) D f) (g : Node n) :
    (ancestry D g).card ≤ 6 := by
  have ha : (parents D g).image Node.out ⊆ g.args :=
    image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
  have hb : (parents D g).card ≤ 2 := by
    have hh : Set.InjOn (Node.out (n := n)) ↑(parents D g) := by
      intro h hh b hb he
      exact of_not_not fun hn => hd.distinct (mem_filter.mp hh).1 (mem_filter.mp hb).1 hn he
    rw [←card_image_of_injOn hh]
    exact (card_le_card ha).trans (card_args g)
  exact (card_union_le _ _).trans ((Nat.add_le_add (card_args g)
    (contacts (parents D g))).trans (by omega))

variable {T : Finset (Node n)}

theorem Triple.ancestor (h : Triple D i T) (hg : g ∈ T) :
    primary i ∈ ancestry D g := by
  obtain ⟨b,hb,hi,ht⟩ := h.cover
  rcases mem_union.mp (ht hg) with h|h
  · exact mem_union_left _ (mem_filter.mp h).2
  exact mem_union_right _ (mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,(mem_filter.mp h).2⟩,hi⟩)

theorem Triple.degree (hd : Essential (basis n) D f) (h : Triple D i T) :
    (T.biUnion (ancestry D)).card ≤ 18 := by
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun g _ => ancestry_le hd g)).trans_eq (by simp [h.size])

def Far (r : ℕ) (i j : Fin n) := i.val+r < j.val ∨ j.val+r < i.val

theorem Far.symm (h : Far r i j) : Far r j i := Or.symm h

def district (r : ℕ) (D : Finset (Node n)) (T : Finset (Node n)) (i : Fin n) :=
  (univ.filter fun j => ¬ Far r i j) ∪
    (univ.filter fun j => primary j ∈ T.biUnion (ancestry D))

theorem Triple.district_le (hd : Essential (basis n) D f) (h : Triple D i T) (r : ℕ) :
    (district r D T i).card ≤ 2*r+19 := by
  apply (card_union_le _ _).trans
  have hh : (univ.filter fun j => ¬Far r i j).image Fin.val ⊆ Icc (i.val-r) (i.val+r) := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hl).2
    unfold Far at this
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hb := card_le_card hh
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at hb
  have hu : (univ.filter fun j => primary j ∈ T.biUnion (ancestry D)).image primary ⊆
      T.biUnion (ancestry D) := image_subset_iff.mpr (fun _ h => (mem_filter.mp h).2)
  have hv := (card_le_card hu).trans (h.degree hd)
  rw [card_image_of_injective _ (primary_injective n)] at hv
  omega

end QGCT.Consistency.Pruning
