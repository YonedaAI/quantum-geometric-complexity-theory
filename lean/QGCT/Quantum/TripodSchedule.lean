module

public import QGCT.Quantum.TripodOld

/-!
# Combining local changes on disjoint sets of labels and gates

The original helpers and covered gates simplify on their old pins. New gates use the new pins throughout the set of discarded gates and their immediate users.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Tripod

open QGCT.BooleanSemantics QGCT.Quantum.Frontier QGCT.Quantum.Localize

variable {n s : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)}
  {A : Finset (Gain C E)} {g h : Fin C.size} {w : Wire n C.size}
  {H B : Finset (Fin C.size)} {z x : BitString n} {T : Finset (Fin n)}

open scoped Classical

/-- Additional savings on gates outside the covered set. Those in B are
discarded entirely and the others are constants or direct aliases. -/
structure Further (M : Assignment A) (T : Finset (Fin n))
    (H B : Finset (Fin C.size)) where
  pins : Fin C.size → Finset (Fin n)
  sub : ∀ g ∈ H, pins g ⊆ T
  small : ∀ g ∈ H, (pins g).card ≤ 6
  fresh : ∀ g ∈ H, g ∉ covered A
  bin : ∀ g ∈ H, Binary C g
  out : Quiet C B (C.outputs 0)
  marked : B ⊆ H
  stops : ∀ g ∈ B, ∀ h, Feeds C g h → h ∈ H ∧ pins h ⊆ pins g
  simple : ∀ g ∈ H, g ∉ B → Bypass C B M.z (pins g) g

namespace Further

variable {M : Assignment A} (D : Further M T H B)

include D in
lemma unaffected (d) (hd : d ∈ B) (h) (e : Feeds C d h) : h ∉ covered A :=
  D.fresh _ (D.stops d hd h e).1

def keep (A : Finset (Gain C E)) (H : Finset (Fin C.size)) :=
  (covered A ∪ H)ᶜ.image main

lemma paid (hg : g ∈ H) : main g ∉ keep A H := by
  intro h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  exact (mem_compl.mp ht) (mem_union_right _ ((main_inj he).symm ▸ hg))

include D in
theorem schedule (ha : Pruned A) :
    Nonempty (Schedule M.circuit (keep A H) (B.image main) M.z (used A ∪ T)) := by
  have hx (t : Fin (C.size*12)) : ∃ Q ⊆ used A ∪ T, Q.card ≤ 6 ∧
      (∀ g ∈ H, t = main g → Q = D.pins g) ∧
      (t ∉ keep A H → t ∉ B.image main → Rule M.circuit (B.image main) M.z Q t) := by
    by_cases he : t ∈ H.image main
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp he
      refine ⟨_,(D.sub g hg).trans subset_union_right,D.small g hg,?_,?_⟩
      · exact fun _ _ h => congrArg _ (main_inj h)
      intro _ hn
      exact new_rule M ha (D.fresh g hg) (D.simple g hg (fun h => hn (mem_image_of_mem _ h)))
    have hn (g) (hg : g ∈ H) (e : t = main g) : False := he (e.symm ▸ mem_image_of_mem _ hg)
    by_cases ht : t ∈ keep A H
    · exact ⟨∅,empty_subset _,Nat.zero_le _,fun _ hg e => (hn _ hg e).elim,
        fun h => (h ht).elim⟩
    have ho : t ∉ (covered A)ᶜ.image main := by
      intro h
      obtain ⟨r,hr,he⟩ := mem_image.mp h
      exact ht (mem_image.mpr ⟨r,mem_compl.mpr (notMem_union.mpr
        ⟨mem_compl.mp hr,fun e => hn _ e he.symm⟩),he⟩)
    obtain ⟨Q,hQ,hc,hs⟩ := old_rule M D.unaffected t ho
    exact ⟨Q,hQ.trans subset_union_left,hc,fun _ hg e => (hn _ hg e).elim,fun _ _ => hs⟩
  choose Q sub small eq rule using hx
  refine ⟨⟨Q,sub,small,quiet_lift M D.out,?_,?_,rule⟩⟩
  · intro g hg
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
    exact paid (D.marked hr)
  intro g hg h e
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hg
  obtain ⟨p,ep,rfl⟩ := lifted_user M ha (D.unaffected r hr) e
  obtain ⟨hp,sp⟩ := D.stops r hr p ep
  exact ⟨paid hp,by rw [eq (addr p 11) _ hp rfl,eq _ _ (D.marked hr) rfl];exact sp⟩

end Further

end QGCT.Quantum.Tripod
