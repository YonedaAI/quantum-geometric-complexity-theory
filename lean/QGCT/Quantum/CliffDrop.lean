module

public import QGCT.Quantum.CliffSpare

/-!
# Omitting the label of a leaf forced by an earlier internal site
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {x : BitString n} {g h q u : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ} {U V L M : Finset (Fin C.size)}
    {r : Fin C.size} {B : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

structure Dropped (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (S : Finset (Fin n)) (b : Bool) (L M B : Finset (Fin C.size))
    (i : Fin n) (q g : Fin C.size) : Prop extends D.Shade k P X Y T U V F S b L M B where
  input : i ∈ S
  early : q ∈ M
  leaf : g ∈ L
  bit : D.Pair g b (.input i) (.gate q)

lemma Shade.droppable (a : D.Shade k P X Y T U V F S b L M B)
    (hq : q ∈ M) (hg : g ∈ L) (he : g ∈ D.exits q) :
    ∃ i, D.Dropped k P X Y T U V F S b L M B i q g := by
  obtain ⟨i,hi,_,hp⟩ := a.value _ hg
  obtain ⟨_,ht⟩ := a.two (safe_front (a.direct (a.leaves hg))).clear.mass hp.left he (by simp)
  exact ⟨i,a,hi,hq,hg,by rw [ht.bit hp] at ht;exact ht⟩

namespace Dropped

variable (a : D.Dropped k P X Y T U V F S b L M B i q g)

include a

lemma other (hr : r ∈ L) (hn : r ≠ g) (hj : j ∈ S) (he : r ∈ D.readers (.input j)) :
    j ∈ S.erase i := by
  refine mem_erase.mpr ⟨?_,hj⟩
  intro e
  subst j
  exact hn (a.unique_leaf _ (a.selected a.input) _ (a.leaves hr) _ (a.leaves a.leaf) he a.bit.left)

lemma remains : (S.erase i).Nonempty := by
  obtain ⟨r,hr,he⟩ := a.reaches _ (mem_union_right _ a.early)
  obtain ⟨j,hj,_,hp⟩ := a.value _ hr
  exact ⟨_,a.other hr (he.trans_lt (exit_lt a.bit.right)).ne hj hp.left⟩

lemma lost : g ∉ D.marks (S.erase i) := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp h
  exact (mem_erase.mp hj).1 (independent.single a.toRegular.independent
    (a.selected (mem_erase.mp hj).2) (a.selected a.input) he a.bit.left)

lemma separate : Disjoint B (D.marks (S.erase i)) := by
  apply disjoint_left.mpr
  intro r hr hm
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hm
  exact (mem_erase.mp hj).1 (card_le_one.mp a.at_most_one _
    (a.affected_return (a.chosen (mem_erase.mp hj).2) (a.outer hr) he) _
    (a.affected_at (a.chosen a.input) (a.sites a.early) a.bit.right a.bit.left))

lemma forced (hr : r ∈ L ∪ M) :
    D.FixedAt (8*P) (S.erase i) b 2 (.gate r) b := by
  apply a.pinned
  intro x px hx ht
  have value (u) (hu : u ∈ L) (hne : u ≠ g) : sig C u x = b := by
    obtain ⟨j,hj,p,hp⟩ := a.value _ hu
    have e : traceAt C x (.input j) = b := ht _ (a.other hu hne hj hp.left)
    rw [hp.equation px (hx _ (mem_union_left _ (a.leaves hu))),e,merge_forces]
  have hq : traceAt C x (.gate q) = b := a.derives _ (mem_union_right _ a.early)
    _ px hx (fun _ h e => value _ h (e.trans_lt (exit_lt a.bit.right)).ne)
  apply a.derives _ hr _ px hx
  intro u hu _
  by_cases h : u = g
  · subst u
    rw [a.bit.swap.equation px (hx _ (mem_union_left _ (a.leaves hu))),hq,merge_forces]
  exact value _ hu h

end Dropped

end QGCT.Quantum.Residual.Frame
