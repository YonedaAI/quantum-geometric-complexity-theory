module

public import QGCT.Masking.QueryVectorTiltFamily

/-!
# Testing relations and diagonal disagreement on every active face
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

abbrev Faces (n j k w : ℕ) := BitString w × (LineTests n j k ⊕
  {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k})

def faceTest (C : Sheets E w) (V : Payload j) (B : Faces n j k w) (x z : BitString j) :=
  let v := C.point (B.1,x)
  let y := shift (E.base v) z
  B.2.elim (fun P => phaseSign (P.2.1.val y) = read P.1 (P.2.2.val ∘ E.write V) v)
    fun π => π.val y ≠ π.val (E.write V v)

theorem face_half (C : Sheets E w) (V : Payload j) (B : Faces n j k w) :
    Half (faceTest C V B) := by
  intro x
  let y := shift (E.base (C.point (B.1,x)))
  have hi : Function.Injective y := by
    apply Function.Involutive.injective
    intro z
    funext i
    simp [y]
  rcases B with ⟨a,P|π⟩
  · by_cases he : ∃ z, faceTest C V (a,.inl P) x z
    · obtain ⟨z,hz⟩ := he
      apply le_trans _ (P.2.1.property.1 (P.2.1.val (y z)))
      apply card_le_card_of_injOn y _ hi.injOn
      intro u hu
      refine mem_filter.mpr ⟨mem_univ _,phaseSign_eq_iff.mp ?_⟩
      exact Eq.trans (mem_filter.mp hu).2 (Eq.symm hz)
    simp [show ∀ z, ¬faceTest C V (a,.inl P) x z from not_exists.mp he]
  apply le_trans _ (π.property.1 (!(π.val (E.write V (C.point (a,x))))))
  apply card_le_card_of_injOn y _ hi.injOn
  intro z hz
  have hh : π.val (y z) ≠ π.val (E.write V (C.point (a,x))) := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  revert hh
  cases π.val (y z) <;> cases π.val (E.write V (C.point (a,x))) <;> decide

theorem faces_count (hj : j≤n) (hs : reserve n k ≤ d) :
    Fintype.card (Faces n j k w) ≤ 2^(w+conflictCost n j d) := by
  have hd : Fintype.card {π : BooleanFunction j // π ∈ decoders j (2^(j-1)) k} ≤
      2^classExponent j k := by
    rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq]
    exact decoder_count ..
  unfold Faces
  rw [Fintype.card_prod,Fintype.card_sum,rows,pow_add]
  apply Nat.mul_le_mul_left
  have hl : classExponent j k ≤ lineCost n j k := by unfold lineCost;omega
  apply (Nat.add_le_add (line_count ..) (hd.trans (Nat.pow_le_pow_right (by decide) hl))).trans
  rw [← mul_two,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (line_room hj hs)


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
