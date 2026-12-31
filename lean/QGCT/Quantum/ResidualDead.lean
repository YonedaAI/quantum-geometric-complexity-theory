module

public import QGCT.Quantum.ResidualLimit

/-!
# Paying a private predecessor of a forced reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}

lemma Rules.exit (a : D.Rules P X Y) (hg : D.Clear Y g) :
    (D.exits g).Nonempty := by
  by_contra hn
  have H : D.Batch P ∅ {g} {g} {g} D.z := by
    refine ⟨empty_subset _,singleton_subset_iff.mpr hg.mass,le_rfl,le_rfl,
      by simp,by simp,by simpa using hg.out.symm,?_,by simp⟩
    intro q hq t ht
    rw [mem_singleton.mp hq] at ht
    exact (hn ⟨_,ht⟩).elim
  exact (singleton_nonempty _).ne_empty (a.pack _ _ _ _ _ H (disjoint_empty_right _)
    (disjoint_singleton_right.mpr hg.free) (by simp))

theorem Rules.no_private (a : D.Rules P X Y) (hi : i ∈ D.selected k X Y)
    (hg : D.Safe Y d g) (hu : D.exits h = {g})
    (he : D.FixedAt P {i} b 1 (.gate g) c)
    (hh : h ∉ Z) (hz : g ∈ Z) (hw : Z ⊆ D.paid P Y {i} b)
    (hc : 3 ≤ Z.card) : False := by
  have hm := hg.private hu
  have hx : insert h Z ⊆ D.mass :=
    insert_subset hm.mass (hw.trans (filter_subset _ _))
  have H : D.Batch P {i} (insert h Z) {h} (insert h Z) (fun _ => b) := by
    refine ⟨singleton_subset_iff.mpr (active_selected hi),hx,
      singleton_subset_iff.mpr (mem_insert_self _ _),le_rfl,?_,by omega,
      by simpa using hm.out.symm,?_,?_⟩
    · rw [card_insert_of_notMem hh,card_singleton]
      omega
    · intro q hq
      obtain rfl := mem_singleton.mp hq
      change D.exits q ⊆ _
      rw [hu]
      exact singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_insert_of_mem hz,by
        simpa using ne_of_mem_of_not_mem hz hh⟩)
    intro q hq
    obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
    have hne : q ≠ h := fun e => hn (mem_singleton.mpr e)
    have hZ := (mem_insert.mp hq).resolve_left hne
    by_cases eq : q = g
    · subst q
      obtain ⟨R,hR,hc,hv⟩ := he
      refine ⟨R,{i},.pass (.fixed c),hR,by omega,le_rfl,by simp,
        .pass _,fun _ => .fixed _,by simp [Form.deps,Atom.deps],?_⟩
      exact fun x px hx hu => (hv x px hx hu).symm
    obtain ⟨f,hf,hd,R,hR,hc,hv⟩ := (mem_filter.mp (hw hZ)).2.2
    refine ⟨R,{i},f,hR,hc,le_rfl,by simp,hf.ordinary,fun _ => hf,?_,hv⟩
    intro p hp
    have pr := D.prior _ _ (hd hp)
    refine ⟨pr.1,pr.2,?_,q,hq,hd hp⟩
    intro hp'
    obtain rfl := mem_singleton.mp hp'
    have hq' : q ∈ D.exits p := mem_filter.mpr ⟨D.mass_live (hx hq),hd hp⟩
    rw [hu] at hq'
    exact eq (mem_singleton.mp hq')
  have hy : Disjoint Y (insert h Z) := by
    apply disjoint_left.mpr
    intro q hq hu
    rcases mem_insert.mp hu with rfl|e
    · exact hm.free hq
    exact (mem_filter.mp (hw e)).2.1 hq
  exact (insert_nonempty _ _).ne_empty (a.pack _ _ _ _ _ H
    (disjoint_singleton_right.mpr (unassigned hi)) hy (by rw [card_insert_of_notMem hh,card_singleton];omega))

lemma at_three {F : Finset (Fin C.size)} (hc : F.card ≤ 3)
    (hg : g ∈ F) (hh : h ∈ F) (hq : q ∈ F)
    (n₁ : g ≠ h) (n₂ : g ≠ q) (n₃ : h ≠ q) : F = {g,h,q} := by
  have h : {g,h,q} ⊆ F := insert_subset hg (insert_subset hh (singleton_subset_iff.mpr hq))
  exact (eq_of_subset_of_card_le h (hc.trans (by simp [n₁,n₂,n₃]))).symm

lemma at_six {F : Finset (Fin C.size)} {r : Fin C.size} (hc : F.card ≤ 6)
    (hg : g ∈ F) (hh : h ∈ F) (hq : q ∈ F) (hu : u ∈ F) (hv : v ∈ F) (hr : r ∈ F)
    (n₁ : g ∉ ({h,q,u,v,r} : Finset _)) (n₂ : h ∉ ({q,u,v,r} : Finset _))
    (n₃ : q ∉ ({u,v,r} : Finset _)) (n₄ : u ∉ ({v,r} : Finset _)) (n₅ : v ≠ r) :
    F = {g,h,q,u,v,r} := by
  have h : {g,h,q,u,v,r} ⊆ F :=
    insert_subset hg (insert_subset hh (insert_subset hq (insert_subset hu
      (insert_subset hv (singleton_subset_iff.mpr hr)))))
  exact (eq_of_subset_of_card_le h (hc.trans (by
    rw [card_insert_of_notMem n₁,card_insert_of_notMem n₂,card_insert_of_notMem n₃,
      card_insert_of_notMem n₄]
    simp [n₅]))).symm

end Frame

end QGCT.Quantum.Residual
