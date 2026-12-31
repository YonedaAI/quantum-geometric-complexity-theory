module

public import QGCT.Quantum.ContourOutside

/-!
# Indexing each direct reader by its unique selected label
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


structure Readers (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) where
  tag : Fin C.size → Fin n
  bit : Fin C.size → Bool
  port : Fin C.size → Wire n C.size
  raw : ∀ g ∈ D.frontline k X Y, tag g ∈ D.doubles k X Y
  reads : ∀ g ∈ D.frontline k X Y, D.Pair g (bit g) (.input (tag g)) (port g)

lemma FullBasin.index (a : D.FullBasin k P X Y T U V F) :
    Nonempty (D.Readers k X Y) := by
  have hT : T.Nonempty := card_pos.mp (by rw [a.total,a.width];omega)
  let _ : Nonempty (Fin n) := ⟨hT.choose⟩
  let _ : Nonempty (Wire n C.size) := ⟨.gate D.out⟩
  have h (g) (hg : g ∈ D.frontline k X Y) :
      ∃ i b p, i ∈ D.doubles k X Y ∧ D.Pair g b (.input i) p := by
    obtain ⟨i,hi,q,ht⟩ := front hg
    obtain ⟨b,p,h⟩ := a.pair hi ht
    exact ⟨_,_,_,double_of_twins hi ht,h⟩
  choose! i b p h₁ h₂ using h
  exact ⟨⟨i,b,p,h₁,h₂⟩⟩

namespace Readers

variable (r : D.Readers k X Y) (a : D.Regular k P X Y)

def later (F : Finset (Fin C.size)) :=
  F.filter fun g => ∃ h ∈ D.readers (.input (r.tag g)), h < g

include a

lemma identify (hg : g ∈ D.frontline k X Y) (hi : i ∈ D.doubles k X Y)
    (hr : g ∈ D.readers (.input i)) : r.tag g = i :=
  independent.single a.independent (r.raw _ hg) hi (r.reads _ hg).left hr

lemma other (hg : g ∈ D.frontline k X Y) (hq : q ∈ D.readers (.input (r.tag g)))
    (hn : q ≠ g) :
    D.readers (.input (r.tag g)) = {g,q} :=
  a.twins (mem_sdiff.mp (r.raw _ hg)).1 ⟨(r.reads _ hg).left,hq,hn.symm⟩

lemma late_unique (hf : F ⊆ D.frontline k X Y) :
    Set.InjOn r.tag (↑(r.later F) : Set (Fin C.size)) := by
  intro g hg h hh he
  obtain ⟨hg,q,hq,hl⟩ := mem_filter.mp hg
  obtain ⟨hh,u,hu,hm⟩ := mem_filter.mp hh
  by_contra ne
  have h₁ := r.other a (hf hg) hq hl.ne
  have h₂ := r.other a (hf hh) hu hm.ne
  rw [he] at h₁
  have eq := h₁.symm.trans h₂
  have h₃ : g = u :=
    mem_singleton.mp ((mem_insert.mp (eq ▸ mem_insert_self g ({q} : Finset _))).resolve_left ne)
  have h₄ : h = q :=
    mem_singleton.mp ((mem_insert.mp (eq.symm ▸ mem_insert_self h ({u} : Finset _))).resolve_left (Ne.symm ne))
  exact hl.not_ge (by rw [h₃,← h₄];exact hm.le)

end Readers

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

lemma tags : U.image r.tag = T := by
  apply Subset.antisymm
  · rw [a.labels]
    exact image_subset_iff.mpr fun g hg => origin (r.raw _ (a.direct hg))
      hg (r.reads _ (a.direct hg)).left
  intro i hi
  obtain ⟨g,hg,hr⟩ := a.represented hi
  exact mem_image.mpr ⟨_,hg,r.identify a.toRegular (a.direct hg) (a.targets hi) hr⟩

lemma distinct : Set.InjOn r.tag (↑U : Set (Fin C.size)) := by
  intro g hg h hh he
  exact a.unique_leaf _ (r.raw _ (a.direct hg)) _ hg _ hh (r.reads _ (a.direct hg)).left
    (he.symm ▸ (r.reads _ (a.direct hh)).left)

lemma controlled (hg : g ∈ F) (he : g ∈ D.exits v) :
    D.Pair g (r.bit g) (.input (r.tag g)) (.gate v) := by
  have hp := r.reads _ (a.fresh hg)
  have hv := feeds he
  rw [hp.deps] at hv
  have eq : Wire.gate v = r.port g := by simpa using hv
  rw [eq]
  exact hp

end FullBasin

end QGCT.Quantum.Residual.Frame
