module

public import QGCT.Masking.QueryVectorBus

/-!
# Both shared resources and absolute row-error counts survive restriction
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable (J : Encoder n j)

theorem Encoder.gates (U : Payload j) :
    poolCost (coordinates U) ≤ poolCost (coordinates (J.write U)) + 1 ∧
    poolCost (coordinates (J.write U)) ≤ poolCost (coordinates U) + J.overhead := by
  simpa only [batchCost_one,one_mul] using And.intro (J.batch_lower U 1) (J.batch_upper U 1)

theorem Encoder.prices (U : Payload j) :
    maximumPrice (coordinates U) ≤ maximumPrice (coordinates (J.write U)) + 1 ∧
    maximumPrice (coordinates (J.write U)) ≤ maximumPrice (coordinates U) + J.overhead := by
  refine ⟨?_,batch_price_add _ (J.batch_upper U)⟩
  simpa using batch_price_add (S:=coordinates U) (T:=coordinates (J.write U)) 1
    (by simpa using J.batch_lower U)

theorem Sparse.overhead {J : Encoder n j} (h : Sparse m l J) (hj : j≤n) (hl : l≤n) :
    J.overhead ≤ 38*(n+1)^2 := by
  unfold Encoder.overhead
  apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h.reference h.control)
    (5*j)) 1).trans
  unfold productCost
  calc
    _ ≤ 2*(15*n^2+3*n+4*n)+n*(2*n+6*n)+2*n+(1+2*n+2*n)+5*n+1 := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le n]

def edits (F G : BitString n → BitString j) := #{x | F x ≠ G x}

theorem Encoder.edits_le (U V : Payload j) :
    edits (J.write U) (J.write V) ≤ Noise.weight J.mask := by
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! h
  apply (mem_filter.mp hx).2
  funext i
  simp [write,offset,h]

theorem Encoder.restrict_edits (U : Payload j) (F : BitString n → BitString j) :
    edits (F ∘ J.embed) U ≤ edits F (J.write U) := by
  unfold edits
  apply card_le_card_of_injOn J.embed _ ((Function.LeftInverse.injective J.section_id).injOn)
  intro y hy
  rw [mem_coe,mem_filter,show J.write U (J.embed y) = U y from congrFun (J.recover U) y]
  exact ⟨mem_univ _,(mem_filter.mp hy).2⟩

theorem Encoder.restrict_cost (F : BitString n → BitString j) (w : ℕ) :
    batchCost (coordinates (F ∘ J.embed)) w ≤ batchCost (coordinates F) w + w := by
  simpa only [coords_comp] using J.embed_wire.batch (coordinates F) w

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
