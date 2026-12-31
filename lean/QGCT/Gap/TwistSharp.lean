module

public import QGCT.Gap.TwistExact

/-!
# The reciprocal budget loss is sharp simultaneously on one pool

The same linearly sized family witnesses every budget up
to an exponential threshold. The unrestricted price is an
integer and the ordinary shared cost has no batch savings.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

variable {o : Mode (Steps r)}

namespace Hard

variable (h : Hard r o)
include h

theorem starts (i : Fin (Steps r)) (hi : i.val = 0) : o i = false := by
  rw [show i = 0 from Fin.ext hi,h.start]

theorem loss (hb : 0 < b) (hl : b ≤ 2^r) (p : SubmodPrice (Size (Steps r)) b) :
    4*p.value (outputs (variant o).family)+r < 4*((variant o).size*b) := by
  obtain ⟨w,hw,hp⟩ := integral_packing_of_price p (variant o).family
  have hi := from_weight (o:=o) hw
  have ht := hi.total
  simp only [row_warp] at ht
  rw [(variant o).total] at hp
  have hc := hi.accumulated h.starts
  have hd := h.bound b hb hl _ (state_zero _ _ _) (hi.bounded _)
  have hs : (variant o).size = (variant o).family.card + 8*Steps r := by
    simp [Graph.size,Edge,Nat.mul_comm]
  rw [hs,add_mul]
  omega

theorem relative (hr : 0 < r) (hb : 0 < b) (hl : b ≤ 2^r)
    (p : SubmodPrice (Size (Steps r)) b) :
    1696*p.value (outputs (variant o).family) + (variant o).size <
      1696*((variant o).size*b) := by
  have hs : (variant o).size ≤ 424*r := by rw [size]; unfold Steps; omega
  have := h.loss hb hl p
  omega

theorem rounding (hb : 0 < b) (hl : 4*b ≤ r)
    (p : SubmodPrice (Size (Steps r)) b) :
    p.value (outputs (variant o).family) + b < (variant o).size*b := by
  have hr := Nat.lt_two_pow_self (n:=r)
  have := h.loss hb (by omega) p
  omega

end Hard

theorem sharp (hr : 0 < r) :
    ∃ F : Family (Size (Steps r)), Nat.card (outputs F) = 272*r+16 ∧
      poolCost (outputs F) = 400*r+24 ∧
      maximumPrice (outputs F) = poolCost (outputs F) ∧
      (∀ R N : ℕ, Slices.Cut.reserveCost (outputs F) R N = N * poolCost (outputs F)) ∧
      (∀ b : ℕ, 0 < b → (Block.Attains F b ↔ 2^(16*r+1) ∣ b)) ∧
      (∀ b : ℕ, 0 < b → b ≤ 2^r → ∀ p : SubmodPrice (Size (Steps r)) b,
        1696*p.value (outputs F)+poolCost (outputs F) < 1696*(poolCost (outputs F)*b)) ∧
      ∀ b : ℕ, 0 < b → 4*b ≤ r → ∀ p : SubmodPrice (Size (Steps r)) b,
        p.value (outputs F)+b < poolCost (outputs F)*b := by
  obtain ⟨o,h⟩ := hard hr
  refine ⟨(variant o).family,?_,?_,?_,?_,fun _ => budget h.starts,?_,?_⟩
  · rw [Chain.outputs_size,count]
    unfold Steps
    omega
  · rw [ordinary h.starts,size]
    unfold Steps
    omega
  · rw [ordinary h.starts,maximum h.starts]
  · intro R N
    rw [ordinary h.starts,(variant o).reserve (maximum h.starts)]
  · rw [ordinary h.starts]
    exact fun _ => h.relative hr
  rw [ordinary h.starts]
  exact fun _ => h.rounding


end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
