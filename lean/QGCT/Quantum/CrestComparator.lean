module

public import QGCT.Quantum.CrestReturn

/-!
# A two-reader comparator at the output of a small tree
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ} {U V L : Finset (Fin C.size)}
    {r t : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad

variable (a : D.Quad k P X Y T b U V F)

include a

lemma three_sites (hg : g ∈ F) (hp : D.Pair g b (.input i) w)
    (hr : (F ∩ D.marks T).card = 2) : 3 ≤ (extra D P Y T b V F).card := by
  obtain ⟨h,hh,t,ht,ne⟩ := one_lt_card.mp (show 1 < (F ∩ D.marks T).card by omega)
  obtain ⟨u,hu⟩ := a.exit (safe_front (a.direct hg)).clear
  obtain ⟨v,hv⟩ := a.exit (safe_front (a.direct (mem_inter.mp hh).1)).clear
  obtain ⟨q,hq⟩ := a.exit (safe_front (a.direct (mem_inter.mp ht).1)).clear
  have nu := a.not_equal hg hp hh hu hv
  have nv := a.not_equal hg hp ht hu hq
  have h₁ := a.sink_fixed hg (Or.inr ⟨_,_,hp⟩)
  have h₂ := a.sink_fixed (mem_inter.mp hh).1 (Or.inl (mem_inter.mp hh).2)
  have h₃ := a.sink_fixed (mem_inter.mp ht).1 (Or.inl (mem_inter.mp ht).2)
  let L := extra D P Y T b V F
  have hu' : u ∈ L := a.first_site hg h₁ hu
  have hv' : v ∈ L := a.first_site (mem_inter.mp hh).1 h₂ hv
  suffices ∃ r ∈ L, r ≠ u ∧ r ≠ v by
    obtain ⟨r,h₄,h₅,h₆⟩ := this
    have hs : {r,u,v} ⊆ L := insert_subset h₄ (insert_subset hu' (singleton_subset_iff.mpr hv'))
    exact le_trans (by simp [h₅,h₆,nu]) (card_le_card hs)
  by_cases nh : q = v
  · subst q
    obtain ⟨hf,r,hr',he,_⟩ := a.second_site (mem_inter.mp hh).1 (mem_inter.mp ht).1 ne h₂ h₃ hv hq
    by_cases ho : r = u
    · subst r
      have hne : g ≠ v := (ne_of_mem_of_not_mem (a.direct hg)
        (mem_sdiff.mp (mem_sdiff.mp (a.gate_out (mem_inter.mp hh).1 hv)).1).2)
      obtain ⟨c,hc⟩ := a.two ((safe_front (a.direct hg)).step hu).clear.mass hu he
        (fun e => hne (Wire.gate.inj e.symm))
      obtain ⟨r,hr,ht⟩ := a.third hg (a.last hr _ hg _ _ hp) hu (hc.constant a.grade h₁ hf)
      exact ⟨r,hr,ht.ne',((exit_lt he).trans ht).ne'⟩
    exact ⟨r,hr',ho,(exit_lt he).ne'⟩
  exact ⟨q,a.first_site (mem_inter.mp ht).1 h₃ hq,nv.symm,nh⟩

lemma limit_exits (hg : g ∈ F) (hp : D.Pair g b (.input i) w) : F.card ≤ 3 := by
  have hu := a.pressure
  have h := a.back
  by_cases hr : (F ∩ D.marks T).card = 2
  · have := a.three_sites hg hp hr
    omega
  have hf := a.sink_fixed hg (Or.inr ⟨_,_,hp⟩)
  by_cases he : 0 < (F ∩ D.marks T).card
  · obtain ⟨u,hh⟩ := card_pos.mp he
    obtain ⟨hh,hs⟩ := mem_inter.mp hh
    have := a.two_sites hg hh (ne_of_mem_of_not_mem hs (a.outside hg hp)).symm
      hf (a.sink_fixed hh (.inl hs))
    omega
  obtain ⟨u,hu'⟩ := a.exit (safe_front (a.direct hg)).clear
  have := card_pos.mpr (show (extra D P Y T b V F).Nonempty from ⟨u,a.first_site hg hf hu'⟩)
  omega

omit a in
structure Comparator (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool)
    (U V F : Finset (Fin C.size)) (β : Fin n) (g h q u : Fin C.size) : Prop
    extends D.Quad k P X Y T b U V F where
  label : β ∈ D.doubles k X Y
  readers : D.Twins β g h
  first : g ∈ F
  second : h ∈ F
  color : ∃ w, D.Pair g b (.input β) w
  before : q ∈ D.exits g
  after : u ∈ D.exits h

lemma comparator : ∃ β g h q u, Comparator D k P X Y T b U V F β g h q u := by
  obtain ⟨β,hβ,g,hg,h,hh,hr⟩ := a.collision a.cap
  have h := (mem_sdiff.mp hβ).1
  obtain ⟨c,w,hc⟩ := a.pair h hr
  obtain ⟨q,hq⟩ := a.exit (safe_front (a.direct hg)).clear
  obtain ⟨u,hu⟩ := a.exit (safe_front (a.direct hh)).clear
  by_cases he : c = b
  · exact ⟨_,_,_,_,_,a,hβ,hr,hg,hh,⟨w,he ▸ hc⟩,hq,hu⟩
  obtain ⟨p,hp⟩ := a.other h hr hc
  have hh' : (!c) = b := by cases c <;> cases b <;> simp_all
  exact ⟨_,_,_,_,_,a,hβ,hr.swap,hh,hg,⟨p,hh' ▸ hp⟩,hu,hq⟩

end Quad

end QGCT.Quantum.Residual.Frame
