module

public import QGCT.Quantum.SatCorrelationToggle

/-!
# Equal complete transcript laws even after observing a linear number of bits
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
def exchange (z : Fin k × Bool) (x : BitString n) :=
  if π.gap x then x + π.mask true z else x

lemma twice_exchange (z : Fin k × Bool) (x : BitString n) :
    π.exchange z (π.exchange z x) = x := by
  cases h : π.gap x
  · simp [exchange,h]
  simp only [exchange,h,ite_true,gap_add,gap_mask,add_zero]
  funext i
  simp [Bool.add_eq_xor]

def swap (z : Fin k × Bool) : Equiv.Perm (BitString n) :=
  ⟨π.exchange z,π.exchange z,π.twice_exchange z,π.twice_exchange z⟩

lemma matched (z : Fin k × Bool) (x : BitString n) :
    π.view true (π.swap z x) = π.view false x := by
  rw [toggle_mode]
  change π.view true (π.exchange z x) = _
  cases h : π.gap x
  · rw [show delta (k:=k) (r:=r) false = 0 from rfl,add_zero]
    simp [exchange,h]
  simp [exchange,h,view_add,view_mask]

/-- Given fewer than 2k observed bits, the permutation of inputs
matches the two complete records and fixes all those bits. -/
theorem couple {S : Finset (Fin n)} (hS : S.card < 2*k) :
    ∃ σ : Equiv.Perm (BitString n), (∀ x, π.view true (σ x) = π.view false x) ∧
      ∀ x, ∀ i ∈ S, σ x i = x i := by
  obtain ⟨z,hz⟩ := π.available hS
  refine ⟨π.swap z,π.matched z,fun x i hi => ?_⟩
  change π.exchange z x i = x i
  unfold exchange
  split
  · simp [hz _ hi,Bool.add_eq_xor]
  rfl

theorem conditional_laws {S : Finset (Fin n)} (hS : S.card < 2*k)
    (c : Record k r × (↥S → Bool)) :
    (cell (π.view true) S c).card = (cell (π.view false) S c).card := by
  obtain ⟨σ,he,hs⟩ := π.couple hS
  symm
  refine card_equiv σ fun x => ?_
  have hk : sample (π.view true) S (σ x) = sample (π.view false) S x :=
    Prod.ext (he x) (funext fun i => hs x _ i.property)
  simp only [cell,mem_filter,mem_univ,hk]

theorem distributions (hk : 0 < k) (c : Record k r) :
    (block (π.view true) c).card = (block (π.view false) c).card := by
  obtain ⟨σ,he,_⟩ := π.couple (S:=∅) (by simp;omega)
  symm
  exact card_equiv σ fun x => by simp only [mem_block,he]

theorem entropy_eq (hk : 0 < k) : entropy (π.view true) = entropy (π.view false) := by
  obtain ⟨σ,he,_⟩ := π.couple (S:=∅) (by simp;omega)
  have h (x) : (level (π.view true) univ (σ x)).card =
      (level (π.view false) univ x).card := by
    change (block (π.view true) (π.view true (σ x))).card =
      (block (π.view false) (π.view false x)).card
    rw [he,distributions π hk]
  rw [entropy,entropy,info,info]
  rw [← Equiv.sum_comp σ (fun x => Real.log (level (π.view true) univ x).card)]
  simp only [h]

end Layout

end QGCT.Quantum.SatCorrelation
