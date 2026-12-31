module

public import QGCT.Quantum.SatCorrelationStencils

/-!
# Odd-mask packing and a control determining parity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {r : ℕ}

namespace Layout

variable (π : Layout n k r)
def index (t : Bool) (i : Fin n) : Option (Fin k × Bool) := match π.symm i with
  | .inl (j,u) => some (j,side t u)
  | .inr _ => none

lemma reads (t : Bool) (z : Fin k × Bool) (i : Fin n) :
    π.mask t z i = true ↔ π.index t i = some z := by
  obtain ⟨j,s⟩ := z
  obtain ⟨(⟨h,u⟩|l),rfl⟩ := π.surjective i
  · by_cases e : h = j <;> simp [mask,index,e,stencil]
  simp [mask,index]

lemma packing (t : Bool) : OddPacking (π.mask t) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one,π.mask_odd t,fun i => ?_⟩
  rw [sum_boole]
  norm_cast
  apply card_le_one.mpr
  intro z hz y hy
  exact Option.some.inj (((π.reads t z i).mp (mem_filter.mp hz).2).symm.trans
    ((π.reads t y i).mp (mem_filter.mp hy).2))

lemma hidden (z : Fin k × Bool) : Period (π.view false) (π.mask false z) := by
  intro x
  rw [view_add,view_mask,show delta (k:=k) (r:=r) (false || false) = 0 by rfl,add_zero]

def recover (c : Record k r) : Bool :=
  (∑ j, ((c.1 j).1 + (c.1 j).2.1 + (c.1 j).2.2)) + c.2.1 + ∑ i, c.2.2.2 i

lemma reveal (x : BitString n) : recover (π.view true x) = parity n x := by
  simp only [recover,view,localBits,left,ite_true,parity_split π,
    Fin.sum_univ_six,← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  exact (show ∀ a b c d e f : Bool,
    a+b+(e+f)+(b+c+d+e)+(b+e) = a+b+c+d+e+f from by decide) _ _ _ _ _ _

lemma available {S : Finset (Fin n)} (hS : S.card < 2*k) :
    ∃ z, ∀ i ∈ S, π.mask true z i = false := by
  by_contra! h
  have hs : univ.image (@some (Fin k × Bool)) ⊆ S.image (π.index true) := by
    intro q hq
    obtain ⟨z,_,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,hm⟩ := h z
    exact mem_image.mpr ⟨i,hi,(π.reads _ _ _).mp (by simpa using hm)⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ he => Option.some.inj he),card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hh
  omega

end Layout

end QGCT.Quantum.SatCorrelation
