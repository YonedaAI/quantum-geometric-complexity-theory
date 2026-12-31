module

public import QGCT.Quantum.RidgeCore

/-!
# The remaining relay gates and the boundary operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x z : BitString n} {g h q u v : Fin C.size}
    {p : Wire n C.size} {b c : Bool} {Y H : Finset (Fin C.size)} {T : Finset (Fin n)}
    {U V : Finset (Fin C.size)} {X' : Finset (Fin n)} {r t : Fin C.size}
    {Y' : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

theorem pay (hf : T.card ≤ F.card + 2)
    (hR : T.card = 5 ∨ (F ∩ D.marks T).card ≤ 1) : ∃ H, Immediate D P Y T b β V g h q u H := by
  let Good := fun v => v ∈ D.paid (8*P) Y T b ∧ v ∉ coreSet D T V {g,h} q ∧
    v ≠ u ∧ Side D P T b β v
  let L := (F \ {g,h}) \ D.marks T
  have base (v) (hv : v ∈ L) : Good v := by
    obtain ⟨he,ht⟩ := mem_sdiff.mp hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp he
    have hd := a.fresh hv
    have h₁ : v ≠ q := ne_of_mem_of_not_mem hd
      (mem_sdiff.mp (mem_sdiff.mp (a.gate_out a.first a.before)).1).2
    have h₂ : v ≠ u := ne_of_mem_of_not_mem hd
      (mem_sdiff.mp (mem_sdiff.mp (a.gate_out a.second a.after)).1).2
    refine ⟨a.boundary hv,?_,h₂,a.fresh_side hv hn⟩
    intro h
    rcases mem_union.mp ((mem_insert.mp h).resolve_left h₁) with h|h
    · exact ht ((mem_union.mp h).resolve_right hn)
    exact a.below_clear h hd
  have finish (W : Finset (Fin C.size)) (hw : T.card - 4 ≤ W.card)
      (hb : ∀ v ∈ W, Good v) : ∃ H, Immediate D P Y T b β V g h q u H := by
    obtain ⟨A,hA,hs⟩ := exists_subset_card_eq hw
    exact ⟨_,a.add (show A.card + 4 = T.card by have := a.label_min;omega)
      (fun _ h => (hb _ (hA h)).1) (fun _ h => (hb _ (hA h)).2.1)
      (fun _ h => (hb _ (hA h)).2.2.1) (fun _ h => (hb _ (hA h)).2.2.2)⟩
  have h₀ : L.card + ((F \ {g,h}) ∩ D.marks T).card = F.card - 2 := by
    rw [← card_pair a.readers.ne,← card_sdiff_of_subset a.pair_bound]
    exact card_sdiff_add_card_inter _ _
  have h₁ : ((F \ {g,h}) ∩ D.marks T).card ≤ (F ∩ D.marks T).card :=
    card_le_card (inter_subset_inter sdiff_subset le_rfl)
  by_cases he : (F ∩ D.marks T).Nonempty
  swap
  · exact finish L (by have := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he);omega) base
  obtain ⟨r,hr⟩ := he
  obtain ⟨v,hv⟩ := a.exit (safe_front (a.fresh (mem_inter.mp hr).1)).clear
  have hn := a.not_equal a.first a.color.choose_spec hr a.before hv
  have hv' := a.first_site (mem_inter.mp hr).1
    (a.sink_fixed (mem_inter.mp hr).1 (Or.inl (mem_inter.mp hr).2)) hv
  have h₂ := a.gate_out (mem_inter.mp hr).1 hv
  have hne : v ∉ L := fun h => (mem_sdiff.mp (mem_sdiff.mp h₂).1).2
    (a.fresh (mem_sdiff.mp (mem_sdiff.mp h).1).1)
  apply finish (insert v L) (by rw [card_insert_of_notMem hne];omega)
  intro t ht
  rcases mem_insert.mp ht with rfl|h
  · exact ⟨(mem_sdiff.mp hv').1,a.disjoint_core h₂ hn.symm,a.no_return hr hv,a.returned_side hr hv⟩
  exact base _ h

variable {m : Fin C.size}

lemma safe (he : Door D T g h q u m p) : D.Clear Y m := by
  obtain ⟨_,_,hp,he⟩ := he
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨i,hi,rfl⟩
  · exact ((safe_front (a.fresh a.second)).step a.after).clear
  · exact ((safe_front (a.fresh a.first)).step a.before).clear
  exact (safe_reader (mem_sdiff.mp (a.targets hi)).1 hp.left).clear

lemma no_raw (ha : D.Regular k P X' Y') (hd : D.doubles k X Y ⊆ D.doubles k X' Y')
    (hP : 1 ≤ P) (he : Door D T g h q u m (.input i)) :
    i ∈ (D.active \ D.doubles k X' Y') ∪ Aᶜ := by
  have hc := a.safe he
  obtain ⟨c,t,hp,he⟩ := he
  by_cases hx : i ∉ A
  · exact mem_union_right _ (mem_compl.mpr hx)
  have hx := not_not.mp hx
  have hi : i ∈ D.active := by
    by_contra hi
    have hf : D.FixedAt P ∅ false 1 (.input i) (D.z i) := by
      refine ⟨{i},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx,hi⟩),by simp [hP],?_⟩
      exact fun x _ h _ => h _ (mem_singleton_self _)
    exact a.no_alias hc (a.collapse hc.mass hp.right hf (by decide))
  refine mem_union_left _ (mem_sdiff.mpr ⟨hi,?_⟩)
  intro hi'
  have hm : m ∈ D.frontline k X' Y' := mem_biUnion.mpr ⟨_,hi',hp.right⟩
  have hf : F ⊆ D.frontline k X' Y' :=
    a.fresh.trans (biUnion_subset_biUnion_of_subset_left _ hd)
  rcases he with ⟨rfl,_⟩|⟨rfl,_⟩|⟨j,hj,rfl⟩
  · exact (mem_sdiff.mp (ha.external (hf a.second) a.after)).2 hm
  · exact (mem_sdiff.mp (ha.external (hf a.first) a.before)).2 hm
  have := independent.single ha.independent hi' (hd (a.targets hj)) hp.right hp.left
  subst i
  exact a.pair_ne hc hp rfl

lemma not_beta (he : Door D T g h q u m (.gate h)) : False := by
  obtain ⟨c,t,hp,hh⟩ := he
  have hm : m ∈ D.exits h := hp.right
  rw [a.only_exit a.hβ a.readers.swap a.after,mem_singleton] at hm
  subst m
  rcases hh with h₁|h₁|⟨i,hi,rfl⟩
  · exact a.pair_ne ((safe_front (a.fresh a.second)).step a.after).clear hp h₁.2
  · exact a.neq h₁.1.symm
  exact (mem_sdiff.mp (a.external (a.fresh a.second) a.after)).2
      (mem_biUnion.mpr ⟨_,a.targets hi,hp.left⟩)

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
