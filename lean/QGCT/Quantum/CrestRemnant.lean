module

public import QGCT.Quantum.CrestBlock

/-!
# The unassigned predecessors left behind a boundary
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {g h u v : Fin C.size} {p w : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {S T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {r : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

lemma leaf_hit (hs : S ⊆ D.doubles k X Y) (hi : i ∈ S) (hg : g ∈ U)
    (hr : g ∈ D.readers (.input i)) : i ∈ T ∧ ∃ w, D.Pair g b (.input i) w := by
  obtain ⟨j,hj,w,hp⟩ := a.leaves _ hg
  have := independent.single a.toRegular.independent (hs hi) (a.targets hj) hr hp.left
  subst j
  exact ⟨hj,_,hp⟩

lemma lost (hs : S ⊆ D.doubles k X Y)
    (hf : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i)) :
    (U ∩ D.marks S).card ≤ 2 := by
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! p hp hr using hf
  let _ : Nonempty (Fin n) := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < T.card by rw [a.four];decide)
    exact ⟨i⟩
  have pick (g) (hg : g ∈ U ∩ D.marks S) : ∃ i ∈ S, g ∈ D.readers (.input i) :=
    mem_biUnion.mp (mem_inter.mp hg).2
  choose! r hr₁ hr₂ using pick
  apply le_trans _ a.back
  apply card_le_card_of_injOn (fun g => p (r g))
  · intro g hg
    have hi := hr₁ g hg
    have ht := (a.leaf_hit hs hi (mem_inter.mp hg).1 (hr₂ _ hg)).1
    exact mem_inter.mpr ⟨hp _ hi,mem_biUnion.mpr ⟨_,ht,hr _ hi⟩⟩
  intro g hg h hh he
  change p (r g) = p (r h) at he
  have hi := hr₁ g hg
  have hj := hr₁ h hh
  have ex : r g = r h := independent.single a.toRegular.independent (hs hi) (hs hj)
    (hr _ hi) (he.symm ▸ hr _ hj)
  obtain ⟨p,hp⟩ := (a.leaf_hit hs hi (mem_inter.mp hg).1 (hr₂ _ hg)).2
  obtain ⟨w,hw⟩ := (a.leaf_hit hs hj (mem_inter.mp hh).1 (hr₂ _ hh)).2
  rw [ex] at hp
  exact a.same_gate (hs hj) hp hw

omit a in
def remnant (D : Frame C A π) (U V : Finset (Fin C.size)) (S : Finset (Fin n)) :=
  V ∪ (U \ D.marks S)

lemma remains (hs : S ⊆ D.doubles k X Y)
    (hf : ∀ i ∈ S, ∃ g ∈ F, g ∈ D.readers (.input i)) :
    5 ≤ (remnant D U V S).card := by
  have hd : Disjoint V (U \ D.marks S) :=
    disjoint_left.mpr fun _ hv hu => a.below_clear hv (a.upper (mem_sdiff.mp hu).1)
  rw [remnant,card_union_of_disjoint hd,a.sites]
  have := a.lost hs hf
  have := card_sdiff_add_card_inter U (D.marks S)
  have := a.inputs
  omega

lemma free (hg : g ∈ remnant D U V S) : D.Clear Y g := by
  rcases mem_union.mp hg with h|h
  · exact a.clear _ h
  exact (safe_front (a.upper (mem_sdiff.mp h).1)).clear

lemma ends (hg : g ∈ remnant D U V S) : D.exits g ⊆ F ∪ V := by
  rcases mem_union.mp hg with h|h
  · exact a.closes _ h
  exact (a.below _ (mem_sdiff.mp h).1).trans subset_union_right

lemma layers (hf : F ⊆ H) : D.Layers 4 H (remnant D U V S) := by
  let p := fun g => if g ∈ V then (V.filter (· < g)).card + 1 else 0
  refine ⟨p,?_⟩
  intro g hg
  constructor
  · unfold p
    split
    · rename_i he
      have hs : V.filter (· < g) ⊂ V :=
        ⟨filter_subset _ _,fun h => (mem_filter.mp (h he)).2.false⟩
      have := card_lt_card hs
      rw [a.sites] at this
      omega
    decide
  intro u hu
  rcases mem_union.mp (a.ends hg hu) with h|h
  · exact Or.inl (hf h)
  refine Or.inr ⟨mem_union_left _ h,?_⟩
  unfold p
  rw [ite_eq_left h]
  split
  · rename_i he
    refine Nat.succ_lt_succ (card_lt_card ⟨?_,?_⟩)
    · intro v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans (exit_lt hu)⟩
    intro hh
    exact (mem_filter.mp (hh (mem_filter.mpr ⟨he,exit_lt hu⟩))).2.false
  omega

end Quad

end QGCT.Quantum.Residual.Frame
