module

public import QGCT.Consistency.Parallel
public import Mathlib.Tactic.Linarith

/-!
# Beyond two gates per selected coordinate

Suppose the four joint sensitivity corners occur for every
selected pair. After arbitrarily fixing any set of selected
coordinates at pairwise distances greater than r, suppose each
remaining pair has two jointly sensitive points of opposite
parity. Then the shared De Morgan gate count, allowing constants
at zero cost, is at least (2 + 1/(10r+97)) times the selected
width minus two. The conclusion applies a fortiori to the usual
CSLib complexity charging all gates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def factor (r : ℕ) := 10*r+97

theorem ratio (hD : Essential (basis n) D f) (hp : Rich f A) (hs : Survives f A r)
    (hn : 2 ≤ A.card) :
    (2*factor r+1)*A.card + 3 ≤ factor r * (D.card+2) := by
  let B := A.filter fun i => ∃ T, Triple D i T
  have hb : B ⊆ A := filter_subset _ _
  have ht : ∀ i ∈ B, ∃ T, Triple D i T := fun _ hi => (mem_filter.mp hi).2
  choose! t ht using ht
  obtain ⟨C,hc,hg,he⟩ := matching hD ht r
  have h₁ := simultaneous hD.generates (fun i hi => ht i (hc hi)) hg hs (hc.trans hb)
  let _ : Inhabited (Node n) := ⟨.flip (fun _ => false)⟩
  have hd : ∀ i ∈ A \ B, ∃ g h, Deep D f i g h := by
    intro i hi
    obtain ⟨hi,hne⟩ := mem_sdiff.mp hi
    exact (classify hD hp hn hi).resolve_left (fun h => hne (mem_filter.mpr ⟨hi,h⟩))
  choose! G H hd using hd
  have h₂ := exceptional hD hp sdiff_subset G H hd
  have h₃ := card_sdiff_add_card_eq_card hb
  unfold factor
  nlinarith only [Nat.mul_le_mul_left (2*r+19) h₁,h₂,h₃,he]

theorem semantic (hf : f ∈ Span (basis n) D) (hp : Rich f A) (hs : Survives f A r)
    (hn : 2 ≤ A.card) :
    (2*factor r+1)*A.card + 3 ≤ factor r * (D.card+2) := by
  obtain ⟨T,ht,h⟩ := minimize hf
  exact (ratio h hp hs hn).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card ht) 2))

theorem program (p : Program signature n k) (hf : f ∈ available interpretation p)
    (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*factor r+1)*A.card + 3 ≤ factor r * (p.cost paid + 2) := by
  obtain ⟨D,hd,h⟩ := program_span p
  exact (semantic (hd hf) hp hs hn).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 2))

theorem improved (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*factor r+1)*A.card + 3 ≤ factor r * (complexity interpretation (single f) + 2) := by
  obtain ⟨c,hc,hm⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  rw [←hm]
  exact (program c.program ⟨c.outputs 0,funext fun x => congrFun (hc x) 0⟩ hp hs hn).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (spent_le _) 2))

end QGCT.Consistency.Pruning
