module

public import QGCT.Quantum.ContourIndex
public import QGCT.Quantum.ContourPack

/-!
# Local payments from assigned or forced operands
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


variable {α : BitString n → Prop}

/-- All the original contexts in H hold at these words. -/
def Present (D : Frame C A π) (α : BitString n → Prop) (H : Finset (Fin C.size)) :=
  ∀ x, α x → π x ∧ ∀ g ∈ H, Fixed x D.z (D.context g)

def Settled (C : Circuit signature n 1) (α : BitString n → Prop) (w : Wire n C.size) :=
  ∃ b, ∀ x, α x → traceAt C x w = b

lemma Settled.saves (h : Settled C α (.gate g)) (D : Frame C A π) :
    D.SavesAt α g := by
  obtain ⟨b,hb⟩ := h
  exact ⟨_,.fixed b,empty_subset _,hb⟩

namespace Pair

variable (a : D.Pair g b p w)
include a

lemma simplify (ha : D.Present α H) (hg : g ∈ H) (hp : Settled C α p) :
    D.SavesAt α g := by
  obtain ⟨c,hc⟩ := hp
  by_cases h : c = b
  · refine ⟨_,.fixed b,empty_subset _,?_⟩
    intro x hx
    rw [a.equation (ha x hx).1 ((ha x hx).2 g hg),hc x hx,h,merge_forces]
    rfl
  have ht : c = !b := by cases c <;> cases b <;> simp_all
  refine ⟨_,.relay w,singleton_subset_iff.mpr ((mem_filter.mp a.right).2),?_⟩
  intro x hx
  rw [a.equation (ha x hx).1 ((ha x hx).2 g hg),hc x hx,ht,merge_passes]
  rfl

lemma forced_at (ha : D.Present α H) (hg : g ∈ H)
    (hp : ∀ x, α x → traceAt C x p = b) :
    Settled C α (.gate g) := by
  refine ⟨b,?_⟩
  intro x hx
  exact (a.equation (ha x hx).1 ((ha x hx).2 g hg)).trans (by rw [hp x hx,merge_forces])

lemma fixed_at (ha : D.Present α H) (hg : g ∈ H)
    (hp : Settled C α p) (hw : Settled C α w) : Settled C α (.gate g) := by
  obtain ⟨c,hc⟩ := hp
  obtain ⟨d,hd⟩ := hw
  refine ⟨operation b c d,?_⟩
  intro x hx
  exact (a.equation (ha x hx).1 ((ha x hx).2 g hg)).trans (by rw [hc x hx,hd x hx])

end Pair

lemma Rules.pay_direct (a : D.Rules P X Y) (ha : D.Present α H)
    (hg : g ∈ H) (hi : i ∈ D.doubles k X Y) (hr : g ∈ D.readers (.input i))
    (hf : Settled C α (.input i)) : D.SavesAt α g := by
  obtain ⟨_,ht⟩ := twins_of_double hi hr
  obtain ⟨_,_,h⟩ := a.pair (mem_sdiff.mp hi).1 ht
  exact h.simplify ha hg hf

lemma Rules.pay_exit (a : D.Rules P X Y) (ha : D.Present α H)
    (hg : g ∈ D.frontline k X Y) (hh : h ∈ H) (he : h ∈ D.exits g)
    (hf : Settled C α (.gate g)) : D.SavesAt α h := by
  obtain ⟨i,hi,_,ht⟩ := front hg
  obtain ⟨_,_,hp⟩ := a.pair hi ht
  obtain ⟨_,hs⟩ := a.successor hi ht hp he
  exact hs.simplify ha hh hf

end QGCT.Quantum.Residual.Frame
