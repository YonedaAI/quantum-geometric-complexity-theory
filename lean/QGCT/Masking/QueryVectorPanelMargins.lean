module

public import QGCT.Masking.QueryVectorPanelFamily

/-!
# Two-sided margins on the active rows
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
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

open Tilt

variable {M : Finset (BitString j)} {E : Encoder n j} {C : Sheets E w}
    {u t : ℕ} {π σ : BooleanFunction j} {U V : Payload j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

set_option synthInstance.maxSize 4096

theorem Spread.diagonal_sheet (hT : Spread C M d k t u T) (he : b<a)
    (hπ : π ∈ decoders j (2^(j-1)) k) (z : BitString w) :
    #{x | π (E.write (T a) (C.point (z,x))) ≠ π (E.write (T b) (C.point (z,x)))} ≤
      span t u - radius t u := by
  let B : Faces n j k w := (z,.inr ⟨π,hπ⟩)
  let P := fun x => faceTest C (T b) B x (T a x)
  have hl : radius t u < #{x ∈ M | ¬P x} := hT.faces.lower a b he B
  have hh := card_filter_add_card_filter_not (s:=M) P
  rw [hT.size] at hh
  apply le_trans (b:=#(M.filter P)) _ (Nat.le_sub_of_add_le ((Nat.add_le_add_left hl.le _).trans hh.le))
  apply card_le_card
  intro x hx
  have hx' := (mem_filter.mp hx).2
  rw [C.write,C.write] at hx'
  refine mem_filter.mpr ⟨?_,?_⟩
  · by_contra hn
    rw [hT.faces.outside a x hn,hT.faces.outside b x hn] at hx'
    exact hx' rfl
  change π (shift (E.base (C.point (z,x))) (T a x)) ≠ π (E.write (T b) (C.point (z,x)))
  rwa [C.write]

theorem Spread.diagonal_le (hT : Spread C M d k t u T) (he : b<a)
    (hπ : π ∈ decoders j (2^(j-1)) k) :
    Noise.edits (π ∘ E.write (T a)) (π ∘ E.write (T b)) ≤
      2^w * (span t u - radius t u) := by
  let P := fun x => π (E.write (T a) x) ≠ π (E.write (T b) x)
  have hs : univ.filter P ⊆ E.live.filter P := by
    intro x hx
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,(mem_filter.mp hx).2⟩
    by_contra hh
    apply (mem_filter.mp hx).2
    apply congrArg π
    funext i
    simp [Encoder.write,Encoder.offset,show E.mask x = false by simpa using hh]
  apply (card_le_card hs).trans
  rw [C.count]
  apply (sum_le_sum (fun z _ => hT.diagonal_sheet he hπ z)).trans
  simp

theorem Spread.diagonal (hT : Spread C M d k t u T) (he : a≠b)
    (hπ : π ∈ decoders j (2^(j-1)) k) :
    Noise.edits (π ∘ E.write (T a)) (π ∘ E.write (T b)) ≤
      2^w * (span t u - radius t u) := by
  rcases he.lt_or_gt with h|h
  · simpa only [Noise.edits,ne_comm] using hT.diagonal_le h hπ
  exact hT.diagonal_le h hπ

theorem Spread.reading (hT : Spread C M d k t u T) (he : b<a)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : Cheap k σ)
    (D : Record n (n+k+2) k (n+k)) :
    2^w * (radius t u + 1) ≤
      #{x ∈ E.live | phaseSign (π (E.write (T a) x)) ≠ read D (σ ∘ E.write (T b)) x} := by
  rw [C.count]
  apply le_trans (b:=∑ _z : BitString w, (radius t u + 1)) (by simp)
  apply sum_le_sum
  intro z _
  let B : Faces n j k w := (z,.inl (D,⟨π,hπ⟩,⟨σ,hσ⟩))
  apply (hT.faces.lower a b he B).trans_le
  apply card_le_card
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [C.write]
  exact (mem_filter.mp hx).2


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
