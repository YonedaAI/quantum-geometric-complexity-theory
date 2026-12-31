module

public import QGCT.Quantum.RidgeExposed

/-!
# The immediate savings for a repeated label
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {r s t : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

omit a in
def Side (D : Frame C A π) (P : ℕ) (T : Finset (Fin n)) (b : Bool) (β : Fin n)
    (v : Fin C.size) :=
  D.FixedAt (8*P) T b 4 (.gate v) b ∨
    ∃ i ∈ D.active, i ≠ β ∧ D.Holds (8*P) T b 4 (fun x => sig C v x = x i)

omit a in
structure Immediate (D : Frame C A π) (P : ℕ) (Y : Finset (Fin C.size))
    (T : Finset (Fin n)) (b : Bool) (β : Fin n)
    (V : Finset (Fin C.size)) (g h q u : Fin C.size) (H : Finset (Fin C.size)) : Prop where
  count : H.card + 2 = 4*T.card
  covers : coreSet D T V {g,h} q ⊆ H
  charge : H ⊆ D.paid (8*P) Y T b
  free : u ∉ H
  side : ∀ v ∈ H, v ∉ coreSet D T V {g,h} q → Side D P T b β v

lemma pair_bound : ({g,h} : Finset _) ⊆ F :=
  insert_subset a.first (singleton_subset_iff.mpr a.second)

lemma disjoint_core (hv : v ∈ D.rest k X Y \ V) (hn : v ≠ q) :
    v ∉ coreSet D T V {g,h} q := by
  have he := mem_sdiff.mp hv
  have hh := (mem_sdiff.mp he.1).2
  exact fun h => (notMem_union.mpr ⟨fun e =>
    hh (union_subset (marked_front a.targets) (a.pair_bound.trans a.fresh) e),he.2⟩)
      ((mem_insert.mp h).resolve_left hn)

lemma core_size : (coreSet D T V {g,h} q).card = 3*T.card + 2 := by
  have hq : q ∉ D.marks T ∪ {g,h} ∪ V :=
    fun e => (mem_sdiff.mp a.registered).2
      (union_subset_union (union_subset_union le_rfl a.pair_bound) le_rfl e)
  have ht : Disjoint (D.marks T) {g,h} := disjoint_insert_right.mpr
    ⟨a.outside a.first a.color.choose_spec,disjoint_singleton_right.mpr a.initial⟩
  have hd : Disjoint (D.marks T ∪ {g,h}) V := disjoint_right.mpr fun _ h e =>
    a.below_clear h ((union_subset (marked_front a.targets) (a.pair_bound.trans a.fresh)) e)
  rw [coreSet,card_insert_of_notMem hq,card_union_of_disjoint hd,card_union_of_disjoint ht,
    a.dual_count,card_pair a.readers.ne]
  have := a.total
  have := a.width
  omega

lemma add {L : Finset (Fin C.size)} (hc : L.card + 4 = T.card)
    (hv : L ⊆ D.paid (8*P) Y T b) (hn : ∀ v ∈ L, v ∉ coreSet D T V {g,h} q)
    (hu : ∀ v ∈ L, v ≠ u) (hs : ∀ v ∈ L, Side D P T b β v) :
    Immediate D P Y T b β V g h q u (L ∪ coreSet D T V {g,h} q) := by
  have hd : Disjoint L (coreSet D T V {g,h} q) := disjoint_left.mpr fun _ h => hn _ h
  refine ⟨by rw [card_union_of_disjoint hd,a.core_size];omega,subset_union_right,?_,?_,?_⟩
  · exact union_subset hv (insert_subset (mem_sdiff.mp a.registered).1
      (union_subset (union_subset (a.grade.marks_paid a.targets b)
        (fun _ h => a.boundary (a.pair_bound h))) (fun _ h => a.enter h)))
  · exact notMem_union.mpr ⟨fun h => hu _ h rfl,
      a.disjoint_core (a.gate_out a.second a.after) a.neq.symm⟩
  exact fun _ h e => hs _ ((mem_union.mp h).resolve_right e)

lemma returned_side (hr : r ∈ F ∩ D.marks T) (hv : v ∈ D.exits r) :
    Side D P T b β v := by
  obtain ⟨i,hi,s,he⟩ := front (a.fresh (mem_inter.mp hr).1)
  obtain ⟨c,w,hp⟩ := a.pair hi he
  obtain ⟨j,p,hc⟩ := a.returned hr
  obtain ⟨_,h⟩ := a.successor hi he hp hv
  rw [hp.bit hc,Bool.not_not] at h
  exact Or.inl (h.force a.grade
    (a.sink_fixed (mem_inter.mp hr).1 (Or.inl (mem_inter.mp hr).2)))

lemma fresh_side (hv : v ∈ F) (hn : v ∉ ({g,h} : Finset _)) :
    Side D P T b β v := by
  obtain ⟨i,hi,c,t,ht,hp⟩ := a.gate_rule hv
  by_cases he : c = b
  · subst c
    exact Or.inl (Holds.weaken (a.sink_fixed hv (Or.inr ⟨_,_,hp⟩)) (by decide))
  have hne : i ≠ β := by
    rintro rfl
    exact hn (a.twins a.hβ a.readers ▸ hp.left)
  refine Or.inr ⟨i,active_selected (mem_sdiff.mp hi).1,hne,?_⟩
  apply ((Holds.join (a.assigned _ ht) (hp.swap.value a.grade T b)).weaken (by decide)).map
  intro x hx
  rw [hx.2,hx.1,Bool.eq_not_of_ne he]
  simpa using merge_passes (!b) (traceAt C x (.input i))

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
