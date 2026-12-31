module

public import QGCT.Quantum.CrestComparator

/-!
# A surviving reader cannot join an assigned return
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x : BitString n} {g h q u v : Fin C.size} {p : Wire n C.size}
    {b : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {r t : Fin C.size} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Quad.Comparator

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma hβ : β ∈ D.selected k X Y := (mem_sdiff.mp a.label).1

lemma fresh : β ∉ T := fun e => a.outside a.first a.color.choose_spec
  (mem_biUnion.mpr ⟨_,e,a.readers.first⟩)

lemma upper : F.card ≤ 3 := a.limit_exits a.first a.color.choose_spec

lemma neq : q ≠ u := a.different a.hβ a.readers a.before a.after

lemma other_color : ∃ v ∈ V, D.Pair h (!b) (.input β) (.gate v) := by
  obtain ⟨v,hv,he⟩ := a.range _ a.second
  obtain ⟨_,ht⟩ := a.other a.hβ a.readers a.color.choose_spec
  obtain ⟨_,hp⟩ := a.two (safe_front (a.direct a.second)).clear.mass
    a.readers.second he (by simp)
  rw [hp.bit ht] at hp
  exact ⟨v,hv,hp⟩

lemma forced : D.FixedAt (8*P) T b 1 (.gate g) b :=
  a.sink_fixed a.first (.inr ⟨_,_,a.color.choose_spec⟩)

lemma registered : q ∈ extra D P Y T b V F := a.first_site a.first a.forced a.before

lemma initial : h ∉ D.marks T := independent.absent a.toRegular.independent
  a.targets a.hβ a.readers.swap a.fresh

omit a in
private lemma absorb (b p r t : Bool) :
    operation (!b) (operation b p r) (operation (!b) p t) = operation (!b) p t := by
  cases b <;> cases p <;> cases r <;> cases t <;> rfl

lemma no_loop (hr : r ∈ F ∩ D.marks T) (hu : u ∈ D.exits r) :
    q ∉ D.exits u := by
  intro hq
  obtain ⟨i,hi,t,ht⟩ := front (a.direct (mem_inter.mp hr).1)
  obtain ⟨_,_,he⟩ := a.returned hr
  obtain ⟨_,hp⟩ := a.two (safe_front (a.direct (mem_inter.mp hr).1)).clear.mass
    ht.first (a.range _ (mem_inter.mp hr).1).choose_spec.2 (by simp)
  rw [hp.bit he] at hp
  have hm := hp.force a.toRules (D.raw P (!b) (mem_singleton_self i))
  obtain ⟨_,_,h₁⟩ := a.other_color
  obtain ⟨_,h₂⟩ := a.successor a.hβ a.readers.swap h₁ a.after
  obtain ⟨_,h₃⟩ := a.successor a.hβ a.readers a.color.choose_spec a.before
  have ne : h ≠ r := ne_of_mem_of_not_mem (mem_inter.mp hr).2 a.initial |>.symm
  have hn := (safe_front (a.direct a.second)).step a.after
  have hv := (safe_front (a.direct a.first)).step a.before
  obtain ⟨_,h₄⟩ := a.two hn.clear.mass a.after hu (fun e => ne (Wire.gate.inj e.symm))
  have nd := ne_of_mem_of_not_mem (a.direct a.first)
    (mem_sdiff.mp (mem_sdiff.mp (a.gate_out a.second a.after)).1).2
  obtain ⟨_,h₅⟩ := a.two hv.clear.mass a.before hq (fun e => nd (Wire.gate.inj e.symm))
  rw [h₄.bit h₂,Bool.not_not] at h₄
  rw [h₅.bit h₃] at h₅
  obtain ⟨p,hg⟩ := a.color
  let R := ({i} : Finset _)
  have hfx := ((((Holds.join hm (hg.value a.toRules R (!b))).join
    (h₁.value a.toRules R (!b))).join (h₄.value a.toRules R (!b))).join
    (h₅.value a.toRules R (!b)))
  have hs : D.Saved P {i} (!b) q := by
    refine Saved.copy hq (hfx.map ?_) (by decide)
    intro x hx
    obtain ⟨⟨⟨⟨er,eg⟩,eh⟩,eu⟩,eq⟩ := hx
    change sig C q x = sig C u x
    change sig C q x = operation (!b) (sig C g x) (sig C u x) at eq
    change sig C u x = operation b (sig C h x) (sig C r x) at eu
    change sig C r x = !b at er
    rw [er,merge_comm,merge_passes] at eu
    rw [eq,eg,eu,eh,absorb]
  have hh := hs.mem hv.clear
  rw [a.receipt hi ht hu hm] at hh
  have hne := (mem_sdiff.mp (mem_sdiff.mp (a.gate_out a.first a.before)).1).2
  simp [a.neq,ne_of_mem_of_not_mem (front_of_twins hi ht) hne |>.symm,
    ne_of_mem_of_not_mem (front_of_twins hi ht.swap) hne |>.symm] at hh

end Quad.Comparator

end QGCT.Quantum.Residual.Frame
