module

public import QGCT.Quantum.RidgeLate

/-!
# An opposite reader cannot return through three equal-polarity links
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {g h q u v : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {r s t l : Fin C.size}

open scoped Classical

variable {F : Finset (Fin C.size)}

/-- The branch with the private direct reader permits a blocker
independently of the fanout of later gates. -/
lemma Fortified.halt (a : D.Fortified k P X Y) (hi : i ∈ D.selected k X Y)
    (ht : D.Twins i g r) (he : q ∈ D.exits g)
    (hq : D.Pair q b (.gate h) (.gate s)) (hn : h ≠ g)
    (h₁ : D.Conducts b q u) (h₂ : D.Conducts b u v) (h₃ : D.Conducts b v t)
    (hr : D.Pair r b (.input i) (.gate t)) : False := by
  have hx := a.only_exit hi ht he
  apply unassigned hi
  exact a.block (mem_filter.mpr ⟨active_selected hi,q,⟨⟨g,r,h,s,u,v,t,b,active_selected hi,
    affordable hi,fun _ h => selected_cheap a.heavy hi h,a.twins hi ht,
    by rw [hx];simp,⟨q,he⟩,(safe_reader hi ht.first).clear.out,hn,hq,h₁,h₂,.inr h₃,hr,
    .inl hx.subset⟩⟩⟩)

lemma Pent.gate_bit (a : D.Pent k P X Y T b U V F) (hg : g ∈ U)
    (hi : i ∈ T) (he : g ∈ D.readers (.input i)) (hr : g ∈ D.exits r) :
    D.Pair g b (.input i) (.gate r) := by
  obtain ⟨t,ht,p,hp⟩ := a.represented_bit _ hi
  have eq := a.unique_leaf _ (a.targets hi) _ hg _ ht he hp.left
  subst t
  obtain ⟨_,h⟩ := a.two (safe_front (a.direct hg)).clear.mass he hr (by simp)
  rw [h.bit hp] at h
  exact h

namespace Fold

variable (a : D.Fold k P X Y T b U V F g h t q v)

include a

lemma avoids (hr : r ∈ D.exits v) (hi : i ∈ T) (hri : r ∈ D.readers (.input i))
    (hl : l ∈ F ∩ D.marks T) (hli : l ∈ D.readers (.input i)) : False := by
  have hn : l ≠ r := ((a.after hl).trans (exit_lt hr)).ne
  have ht : D.Twins i l r := ⟨hli,hri,hn⟩
  have hs := (mem_sdiff.mp (a.targets hi)).1
  have hp := a.gate_bit (a.trapped hr) hi hri hr
  have he : D.Conducts b q v := Or.inr ⟨_,a.second.swap⟩
  simp only [a.returns_at,mem_insert,mem_singleton] at hl
  rcases hl with rfl|rfl|rfl
  · exact a.halt hs ht a.first.left a.first.swap a.gh.symm he (.inl rfl) (.inl rfl) hp
  · exact a.halt hs ht a.first.right a.first a.gh he (.inl rfl) (.inl rfl) hp
  have n : q ≠ l := ne_of_mem_of_not_mem (a.fresh (mem_inter.mp a.rt).1)
    (mem_sdiff.mp (a.external (a.fresh (mem_inter.mp a.rg).1) a.first.left)).2 |>.symm
  exact a.halt hs ht a.second.left a.second.swap n (.inl rfl) (.inl rfl) (.inl rfl) hp

end Fold

end QGCT.Quantum.Residual.Frame
