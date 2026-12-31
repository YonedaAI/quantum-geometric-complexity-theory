module

public import QGCT.Quantum.CrestStem

/-!
# The return obstruction along one or two additional merges
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {U V : Finset (Fin C.size)} {r s t : Fin C.size}

open scoped Classical

def LastStep (D : Frame C A π) (q u v : Fin C.size) (b : Bool) :=
  v ∈ ({q,u} : Finset _) ∨ ∃ w, D.Pair v (!b) (.gate u) w

lemma Fortified.stopped (a : D.Fortified k P X Y)
    (hi : i ∈ D.selected k X Y) (ht : D.Twins i g r)
    (hp : D.Pair g b (.input i) p)
    (hq : D.Pair q (!b) (.gate h) (.gate s))
    (hu : D.Pair u (!b) (.gate q) (.gate t))
    (hv : D.LastStep q u v b) (hne : h ≠ g)
    (hf : D.exits g ⊆ {q,u}) (he : (D.exits q).card ≤ 2)
    (hr : r ∈ D.exits v) : False := by
  obtain ⟨_,hh⟩ := a.other hi ht hp
  obtain ⟨_,ha⟩ := a.two (safe_reader hi ht.second).clear.mass ht.second hr (by simp)
  rw [ha.bit hh] at ha
  have hs := safe_reader hi ht.first
  apply unassigned hi
  obtain ⟨w,hw⟩ := a.exit hs.clear
  exact a.block (mem_filter.mpr ⟨active_selected hi,q,⟨⟨g,r,h,s,u,u,v,!b,active_selected hi,
    affordable hi,fun _ h => selected_cheap a.heavy hi h,a.twins hi ht,hf,⟨w,hw⟩,
    hs.clear.out,hne,hq,Or.inr ⟨_,hu⟩,Or.inl rfl,
    hv.elim (fun e => (mem_insert.mp e).imp_right (fun h => Or.inl (mem_singleton.mp h)))
      (fun h => Or.inr (Or.inr h)),ha,Or.inr he⟩⟩⟩)

lemma Root.prevent (a : D.Root k P X Y U q b) (hr : D.Basin k P X Y U V)
    (hu : D.Pair u (!b) (.gate q) (.gate t)) (hv : D.LastStep q u v b)
    (hi : i ∈ D.doubles k X Y)
    (ht : D.Twins i g r) (he : q ∈ D.exits g ∨ u ∈ D.exits g)
    (hr' : r ∈ D.exits v) : False := by
  have hs := (mem_sdiff.mp hi).1
  obtain ⟨c,p,hp⟩ := hr.pair hs ht
  have hf : D.exits g ⊆ {q,u} := by
    rcases he with h|h
    · rw [hr.only_exit hs ht h]
      simp
    rw [hr.only_exit hs ht h]
    simp
  have h₁ : c = b := by
    rcases he with h|h
    · obtain ⟨_,h'⟩ := hr.successor hs ht hp h
      obtain ⟨_,_,h''⟩ := a.color
      simpa using h'.bit h''
    obtain ⟨_,h'⟩ := hr.successor hs ht hp h
    simpa using h'.bit hu
  subst c
  have h₂ := a.extra hu.left
  obtain ⟨_,_,g',_,_,_,_,_,J⟩ := a
  by_cases h : g' = g
  · exact hr.stopped hs ht hp J.site.swap hu hv (h ▸ J.gj.symm) hf h₂ hr'
  exact hr.stopped hs ht hp J.site hu hv h hf h₂ hr'

end QGCT.Quantum.Residual.Frame
