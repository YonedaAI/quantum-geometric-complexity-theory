module

public import QGCT.Quantum.CliffReverse
public import QGCT.Quantum.RidgeReturn

/-!
# The latest internal site when there are only three direct exits
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i j : Fin n} {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {T : Finset (Fin n)}
    {e : ℕ} {U V : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

structure Tip (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (v : Fin C.size) : Prop extends D.Six k P X Y T U V F where
  last : v ∈ V
  latest : ∀ q ∈ V, q ≤ v
  few : F.card ≤ 3

namespace Tip

variable (a : D.Tip k P X Y T U V F v)

include a

lemma top : D.exits v ⊆ F := a.border.symm ▸ a.terminal a.last a.latest

lemma capacity : 2 ≤ (D.exits v).card :=
  a.terminal_size (a.clear a.last) (a.top.trans a.fresh)

lemma paired : D.Repeated k X Y F :=
  a.repeated le_rfl (fun _ h => a.interior_exits h) le_rfl
    (card_pos.mp (by have := a.min;omega)) (by have := a.few;omega)
    (Or.inl (by have := a.few;rw [a.gates];omega))

lemma outside_bound : (F \ D.exits v).card ≤ 1 := by
  rw [card_sdiff_of_subset a.top]
  have := a.capacity
  have := a.few
  omega

lemma from_earlier (_hg : g ∈ V) (hn : g ≠ v) (hd : q ∈ D.exits g) (hf : q ∈ F) :
    q ∈ F \ D.exits v :=
  mem_sdiff.mpr ⟨hf,fun e => hn (a.reader_unique a.last e (a.fresh hf) hd)⟩

lemma leaves_clear (hp : D.Repeated k X Y (D.exits v)) :
    T ⊆ D.outgoing k X Y univ ∧ Disjoint (D.perimeter k X Y V) (D.marks T) := by
  obtain ⟨i,hi,g,hg,h,hh,ht⟩ := hp
  have hn := a.twin_fresh hi (a.top hg) (a.top hh) ht
  have he : D.readers (.input i) ⊆ D.exits v := by
    rw [a.twins (mem_sdiff.mp hi).1 ht]
    exact insert_subset hg (singleton_subset_iff.mpr hh)
  have hc : i ∈ Six.affected D k X Y T V :=
    mem_union_right _ (mem_filter.mpr ⟨hi,v,a.last,a.clear a.last,he⟩)
  refine ⟨fun _ hj => a.shared hj hc (ne_of_mem_of_not_mem hj hn),disjoint_left.mpr ?_⟩
  intro q hq hm
  obtain ⟨j,hj,hr⟩ := mem_biUnion.mp hm
  obtain ⟨u,hu,he⟩ := mem_biUnion.mp (mem_inter.mp hq).2
  have eq := card_le_one.mp a.at_most_one _ (a.affected_at hj hu he hr) _ hc
  exact hn (eq ▸ hj)

lemma plain (hp : D.Repeated k X Y (D.exits v)) (hg : g ∈ V) :
    D.exits g ⊆ F ∪ V := by
  intro q hq
  rcases mem_union.mp (a.next_layer hg hq) with h|h
  · rw [a.border]
    exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun e =>
      disjoint_left.mp (a.leaves_clear hp).2 h (a.marks e)⟩)
  exact mem_union_right _ h

lemma single (hp : D.Repeated k X Y (D.exits v)) (hg : g ∈ V) :
    (D.exits g ∩ V).card ≤ 1 := by
  have hi : (V.erase v).card = 4 := by rw [card_erase_of_mem a.last,a.five]
  have hv : (D.exits v ∩ V).card = 0 := by
    apply card_eq_zero.mpr
    exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ h e =>
      a.below_clear e (a.fresh (a.top h)))
  have hsum := D.incidence V (a.middle.trans sdiff_subset)
  rw [show ∑ g ∈ V, (D.contacts V g).card = 4 from a.four,
    ← add_sum_erase _ _ a.last,hv,zero_add] at hsum
  have h (q) (hq : q ∈ V.erase v) : 1 ≤ (D.exits q ∩ V).card := by
    obtain ⟨hn,hq⟩ := mem_erase.mp hq
    by_contra! he
    have hs : D.exits q ⊆ F := fun _ e => (mem_union.mp (a.plain hp hq e)).resolve_right
      fun h => he.not_ge (card_pos.mpr ⟨_,mem_inter.mpr ⟨e,h⟩⟩)
    have h₁ := a.terminal_size (a.clear hq) (hs.trans a.fresh)
    have h₂ : D.exits q ⊆ F \ D.exits v :=
      fun _ e => a.from_earlier hq hn e (hs e)
    have := (card_le_card h₂).trans a.outside_bound
    omega
  by_contra! hbad
  have hn : g ≠ v := fun e => by subst g;omega
  have hh := sum_lt_sum h ⟨_,mem_erase.mpr ⟨hn,hg⟩,hbad⟩
  rw [sum_const,smul_eq_mul,mul_one,hi,hsum] at hh
  omega

end Tip

end QGCT.Quantum.Residual.Frame
