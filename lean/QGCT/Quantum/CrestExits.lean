module

public import QGCT.Quantum.CrestLive

/-!
# How many extra sites a comparator pays
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b : Bool} {Y H : Finset (Fin C.size)}
    {T : Finset (Fin n)} {e : ℕ} {U V : Finset (Fin C.size)} {r : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma nonmarker (hr : r ∈ F ∩ D.marks T) (hu : u ∈ D.exits r) :
    3 ≤ (extra D P Y T b V F).card := by
  have he := a.sink_fixed (mem_inter.mp hr).1 (Or.inl (mem_inter.mp hr).2)
  have hs := (safe_front (a.direct a.second)).step a.after
  have hn : h ≠ r := (ne_of_mem_of_not_mem (mem_inter.mp hr).2 a.initial).symm
  obtain ⟨_,hv⟩ := a.two hs.clear.mass hu a.after (fun e => hn (Wire.gate.inj e))
  obtain ⟨_,_,hh⟩ := a.other_color
  obtain ⟨_,hp⟩ := a.successor a.hβ a.readers.swap hh a.after
  rw [hv.bit hp,Bool.not_not] at hv
  have hf := hv.force a.grade he
  have hd := a.gate_out a.second a.after
  obtain ⟨v,hv',he'⟩ := a.merged (mem_sdiff.mp hd).1 (a.direct a.second)
    (a.direct (mem_inter.mp hr).1) hn (feeds a.after) (feeds hu)
  have hv₁ : v ∈ D.exits u := mem_filter.mpr ⟨(mem_sdiff.mp hv').1,he'⟩
  have hq : v ≠ q := ne_of_mem_of_not_mem hv₁ (a.no_loop hr hu)
  have ht := a.away (a.exit_rest hd hv₁ hv') (a.grade.earn (hs.step hv₁).clear hv₁ hf (by decide))
  have hel := a.first_site (mem_inter.mp hr).1 he hu
  have hp : {v,q,u} ⊆ extra D P Y T b V F :=
    insert_subset ht (insert_subset a.registered (singleton_subset_iff.mpr hel))
  exact le_trans (by simp [hq,(exit_lt hv₁).ne',a.neq]) (card_le_card hp)

lemma overlaps : (F ∩ D.marks T).card + 2 ≤ F.card := by
  have hs : {g,h} ⊆ F \ D.marks T :=
    insert_subset (mem_sdiff.mpr ⟨a.first,a.outside a.first a.color.choose_spec⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨a.second,a.initial⟩))
  have h := card_le_card hs
  rw [card_pair a.readers.ne] at h
  have := card_sdiff_add_card_inter F (D.marks T)
  omega

omit a in
def coreSet (D : Frame C A π) (T : Finset (Fin n)) (V F : Finset (Fin C.size)) (q : Fin C.size) :=
  insert q (D.marks T ∪ F ∪ V)

lemma core_size : (coreSet D T V F q).card + (F ∩ D.marks T).card = 12 + F.card := by
  have hh := (mem_sdiff.mp a.registered).2
  have he := card_union_add_card_inter F (D.marks T)
  rw [union_comm,a.leaf_count] at he
  have hd : Disjoint (D.marks T ∪ F) V := disjoint_right.mpr fun _ h e =>
    a.below_clear h ((union_subset (marked_front a.targets) a.direct) e)
  rw [coreSet,card_insert_of_notMem hh,card_union_of_disjoint hd,a.sites]
  omega

lemma marker : u ∉ coreSet D T V F q := by
  have he := mem_sdiff.mp (a.gate_out a.second a.after)
  have hn := (mem_sdiff.mp he.1).2
  exact fun h => (notMem_union.mpr ⟨fun e =>
    hn (union_subset (marked_front a.targets) a.direct e),he.2⟩)
      ((mem_insert.mp h).resolve_left a.neq.symm)

lemma pay : ∃ H ⊆ D.paid (8*P) Y T b, H.card = 12 + F.card ∧
    coreSet D T V F q ⊆ H ∧ u ∉ H ∧ (F.card = 2 → H = coreSet D T V F q) := by
  have hp : coreSet D T V F q ⊆ D.paid (8*P) Y T b := insert_subset
    (mem_sdiff.mp a.registered).1 (union_subset (union_subset
      (a.grade.marks_paid a.targets b) (fun _ h => a.boundary h)) (fun _ h => a.enter h))
  have h₁ := a.core_size
  have h₂ := a.overlaps
  have h₃ := a.upper
  by_cases he : (F ∩ D.marks T).Nonempty
  · obtain ⟨r,hr⟩ := he
    have := card_pos.mpr (show (F ∩ D.marks T).Nonempty from ⟨_,hr⟩)
    obtain ⟨v,hv⟩ := a.exit (safe_front (a.direct (mem_inter.mp hr).1)).clear
    have hn : u ≠ v := by
      rintro rfl
      have := a.nonmarker hr hv
      have := a.pressure
      omega
    have hne := a.not_equal a.first a.color.choose_spec hr a.before hv
    have hv' := a.first_site (mem_inter.mp hr).1
      (a.sink_fixed (mem_inter.mp hr).1 (.inl (mem_inter.mp hr).2)) hv
    have ht : v ∉ coreSet D T V F q := fun h =>
      (mem_sdiff.mp hv').2 ((mem_insert.mp h).resolve_left hne.symm)
    exact ⟨_,insert_subset (mem_sdiff.mp hv').1 hp,
      by rw [card_insert_of_notMem ht];omega,subset_insert _ _,
      fun h => a.marker ((mem_insert.mp h).resolve_left hn),fun _ => by omega⟩
  have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
  exact ⟨_,hp,by omega,le_rfl,a.marker,fun _ => rfl⟩

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
