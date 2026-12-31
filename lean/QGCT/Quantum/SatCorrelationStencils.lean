module

public import QGCT.Quantum.SatCorrelationViews

/-!
# Two disjoint families of translated triples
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
/-- Columns 0,1,2 and 3,4,5 give the two hidden toggles. Columns
0,1,3 and 2,4,5 give the two exchanges between the observations. -/
def side (exchange : Bool) (u : Fin 6) :=
  if exchange then decide (u.val = 2 ∨ 4 ≤ u.val) else decide (3 ≤ u.val)

def stencil (t s : Bool) := fun u => decide (side t u = s)

def mask (exchange : Bool) (z : Fin k × Bool) : BitString n := fun i =>
  match π.symm i with
  | .inl (j,u) => if j = z.1 then stencil exchange z.2 u else 0
  | .inr _ => 0

lemma bit_mask (t : Bool) (z : Fin k × Bool) (j : Fin k) (u : Fin 6) :
    π.bit (π.mask t z) j u = if j = z.1 then stencil t z.2 u else 0 := by
  simp [bit,mask]

lemma tail_mask (t : Bool) (z : Fin k × Bool) : π.tailBits (π.mask t z) = 0 := by
  funext i
  simp [tailBits,mask]

lemma local_mask (t : Bool) (z : Fin k × Bool) : π.localBits (π.mask t z) = 0 := by
  funext j
  by_cases h : j = z.1
  · simp only [localBits,bit_mask,ite_eq_left h,Pi.zero_apply]
    exact (show ∀ t s : Bool, (stencil t s 0 + stencil t s 1,
      stencil t s 4 + stencil t s 5,stencil t s 1 + stencil t s 2 + stencil t s 3 +
      stencil t s 4) = (0:Bool × Bool × Bool) from by decide) t z.2
  simp only [localBits,bit_mask,ite_eq_right h,add_zero]
  rfl

lemma gap_mask (z : Fin k × Bool) : π.gap (π.mask true z) = 0 := by
  refine sum_eq_zero fun j _ => ?_
  rw [bit_mask,bit_mask]
  split
  · exact (show ∀ s : Bool, stencil true s 2 + stencil true s 4 = 0 from by decide) z.2
  exact zero_add _

lemma view_mask (m t : Bool) (z : Fin k × Bool) :
    π.view m (π.mask t z) = delta (m || t) := by
  rw [view,local_mask,tail_mask,sum_eq_single z.1,sum_eq_single z.1]
  · simp only [left,right,bit_mask,ite_true]
    exact (show ∀ m t s : Bool, ((0:Fin k → Bool × Bool × Bool),
      stencil t s 1 + stencil t s (if m then 4 else 2),
      stencil t s 3 + stencil t s (if m then 2 else 4),(0:BitString r)) = delta (m || t) from by
        intro m t s; cases m <;> cases t <;> cases s <;> rfl) m t z.2
  · intro j _ hj
    simp [right,bit_mask,hj]
  · simp
  · intro j _ hj
    simp [left,bit_mask,hj]
  simp

lemma parity_split (x : BitString n) :
    parity n x = (∑ j, ∑ u, π.bit x j u) + ∑ l, π.tailBits x l := by
  rw [parity,parityOn_eq_sum,← Equiv.sum_comp π x,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  rfl

lemma mask_odd (t : Bool) (z : Fin k × Bool) : parity n (π.mask t z) = true := by
  rw [parity_split,tail_mask,sum_eq_single z.1]
  · simp only [bit_mask,ite_true,Pi.zero_apply,sum_const_zero,add_zero,Fin.sum_univ_six]
    exact (show ∀ t s : Bool, stencil t s 0 + stencil t s 1 + stencil t s 2 +
      stencil t s 3 + stencil t s 4 + stencil t s 5 = true from by decide) t z.2
  · intro j _ hj
    simp [bit_mask,hj]
  simp

end Layout

end QGCT.Quantum.SatCorrelation
