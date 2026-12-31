module

public import QGCT.Quantum.CounterRelabel

/-!
# Separating the fixed arcs and two variable tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token QGCT.Quantum.Token.Node

variable {m : ℕ} {I P : Type} {X Y : I → P → Bool}
    {σ τ : Perm P} {u v : Node I P}

open scoped Classical

variable [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

def blank : I → P → Bool := fun _ _ => false

def inPair (ip : I × P) : Node I P × Node I P := (.port ip.2,.c ip.1)

def outPair (ip : I × P) : Node I P × Node I P := (.d ip.1,.port ip.2)

def enabled (X : I → P → Bool) := univ.filter fun ip : I × P => X ip.1 ip.2 = true

def support (X Y : I → P → Bool) := univ.filter fun uv : Node I P × Node I P =>
  Arc 1 X Y uv.1 uv.2

def fixed (I P : Type) [Fintype I] [Fintype P] : Finset (Node I P × Node I P) :=
  support blank blank

omit [DecidableEq I] [DecidableEq P] [Fintype I] [Fintype P] in
lemma static {X Y : I → P → Bool} (h : Arc (1 : Perm P) blank blank u v) :
    Arc 1 X Y u v := by
  cases h with
  | incoming _ _ h | outgoing _ _ h => cases h
  | link p => exact .link _
  | bc i => exact .bc _
  | cb i => exact .cb _
  | cd i => exact .cd _
  | de i => exact .de _
  | ed i => exact .ed _
  | ef i => exact .ef _
  | fe i => exact .fe _
  | bb i j => exact .bb _ _
  | fb i j => exact .fb _ _
  | bt i => exact .bt _
  | ft i => exact .ft _
  | tf i => exact .tf _

lemma decomposition (X Y : I → P → Bool) :
    support X Y = fixed I P ∪ (enabled X).image inPair ∪ (enabled Y).image outPair := by
  ext ⟨u,v⟩
  simp only [support,fixed,mem_union,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    cases h with
    | incoming i p h => exact Or.inl (Or.inr (mem_image.mpr
        ⟨(i,p),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
    | outgoing i p h => exact Or.inr (mem_image.mpr
        ⟨(i,p),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)
    | _ => exact Or.inl (Or.inl (by constructor))
  rintro ((h|h)|h)
  · exact static h
  · obtain ⟨⟨i,p⟩,hi,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact .incoming i p (mem_filter.mp hi).2
  obtain ⟨⟨i,p⟩,hi,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact .outgoing i p (mem_filter.mp hi).2

end QGCT.Quantum.Counter
