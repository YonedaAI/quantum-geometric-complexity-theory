module

public import QGCT.Quantum.EscapeSupply

/-!
# The cost of exits from the retained gates

A pure retained gate without another retained successor must either meet a paid gate, have high fan-out, lie in the transition, be exceptional or carry the output.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Escape

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)


def exceptions (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :=
  extra A ∪ leftovers A ∪ large C k ∪ transition A k t

lemma exceptional_count (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :
    (exceptions A k t).card ≤
       (extra A).card+(leftovers A).card+(large C k).card+(transition A k t).card := by
  have := card_union_le (extra A) (leftovers A)
  have := card_union_le (extra A ∪ leftovers A) (large C k)
  have := card_union_le (extra A ∪ leftovers A ∪ large C k) (transition A k t)
  unfold exceptions
  omega

lemma end_wire (ho : g ∈ outer A k t) (hp : Pure C g)
    (hn : g ∉ supply C (outer A k t) (outer A k t))
    (he : g ∉ exceptions A k t) : Wire.gate g ∈ insert (C.outputs 0) (narrow A) := by
  have ha := (mem_sdiff.mp ho).1
  have hs := (mem_sdiff.mp (mem_sdiff.mp ha).1).2
  simp only [exceptions,mem_union,not_or] at he
  have hcov : g ∉ covered A := fun h => he.1.1.1 (mem_sdiff.mpr ⟨h,hs⟩)
  by_cases h : C.outputs 0 = .gate g
  · exact mem_insert.mpr (.inl h.symm)
  have hb : Binary C g := le_of_not_gt fun h' =>
    he.1.1.2 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h'⟩,hcov⟩)
  have hk : (users C g).card ≤ k := le_of_not_gt fun h' =>
    he.1.2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have nx : ¬ users C g ⊆ reserved A ∪ layer A k t := fun h' =>
    he.2 (mem_sdiff.mpr ⟨layer_step.mpr ⟨ha,hb,h,hk,h'⟩,(mem_sdiff.mp ho).2⟩)
  obtain ⟨r,hr,nr⟩ := not_subset.mp nx
  have er := mem_users.mp hr
  have ns := notMem_union.mp nr
  have sp : r ∈ spent A := by
    by_contra e
    have hu : r ∈ available A :=
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_compl.mpr ns.1,e⟩,fun hh => Pivotal.no_gate hh er⟩
    exact hn (mem_supply.mpr ⟨ho,r,mem_sdiff.mpr ⟨hu,ns.2⟩,er⟩)
  exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨mem_biUnion.mpr ⟨r,spent_sub A sp,er⟩,fun hx => hcov (gate_inside.mp hx)⟩,hp⟩)

theorem outer_count (A : Finset (Gain C (arcInputs m))) (k t : ℕ) :
    (supply C (reserved A) (outer A k t)).card ≤ (outer A k t).card+
      (narrow A).card+(extra A).card+(leftovers A).card+
        (large C k).card+(transition A k t).card+1 := by
  let S := outer A k t
  let T := S.filter (Pure C)
  let V := T \ supply C S S
  have hd : Disjoint (reserved A) S := disjoint_left.mpr fun _ hr h =>
    outside (mem_sdiff.mp h).1 hr
  have hw : (V \ exceptions A k t).card ≤ (insert (C.outputs 0) (narrow A)).card := by
    apply card_le_card_of_injOn Wire.gate _ (fun _ _ _ _ e => Wire.gate.inj e)
    intro g hg
    obtain ⟨hv,he⟩ := mem_sdiff.mp hg
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hv
    obtain ⟨ho,hp⟩ := mem_filter.mp ht
    exact end_wire ho hp hn he
  have hx : (supply C (reserved A) S).card+(supply C S S).card ≤ S.card+T.card :=
    supplies hd
  have := card_insert_le (C.outputs 0) (narrow A)
  have := exceptional_count A k t
  have : V.card ≤ (V \ exceptions A k t).card+(exceptions A k t).card :=
    card_le_card_sdiff_add_card
  have : T.card ≤ V.card+(supply C S S).card := card_le_card_sdiff_add_card
  change (supply C (reserved A) S).card ≤ S.card+_+_+_+_+_+1
  omega

end QGCT.Quantum.Escape
