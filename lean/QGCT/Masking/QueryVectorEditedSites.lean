module

public import QGCT.Masking.QueryVectorBinaryOptimum

/-!
# Unit edit costs in simultaneous agreement and normalized rank bounds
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

variable {r : ℕ} {E : Encoder n j} {U V : Payload j} {π σ : BooleanFunction j}
set_option synthInstance.maxSize 2048

variable {t : ℕ} {T : Fin (m+1) → Payload j}

variable [Fintype I] [DecidableEq I] {a b : Fin (m+1)}

theorem Family.edited_site (hT : Family E t k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (f g : BooleanFunction n) (i : I) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    (2^n)^(Fintype.card I-1)*(r+1-(x+y)) ≤
      #{z | scalar f (z i) ≠ scalar g (ρ z i)} := by
  have hh := hT.phase_stable he hπ hσ ρ A B q hc (singleton_nonempty i) (singleton_nonempty i) f g
  dsimp only at hh ⊢
  rw [Subsingleton.elim (fun a b : I => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq I),card_singleton] at hh
  apply le_trans _ (show #{z | phase f {i} z ≠ phase g {i} (ρ z)} ≤
    #{z | scalar f (z i) ≠ scalar g (ρ z i)} from ?_)
  · rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add.mpr (hh.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ charge_one) _))
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hz).2 ?_⟩
  have ht : f (z i) = g (ρ z i) := congrFun h 0
  simp [phase,QGCT.Langlands.Arithmetic.walsh,ht]

theorem Family.edited_normalized {K : Type*} [Field K]
    (hT : Family E t k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm R) (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (f g : BooleanFunction n) (M : Matrix R R K)
    (hu : LabelSupport (labels (scalar f)) (labels (scalar g)) M) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    shortfall (Fintype.card R) (M - QGCT.GeometricComplexity.basisMap K ρ).rank ^ 2 ≤
      remainder n (r+1-(x+y)) ^ (Fintype.card I-k) :=
  rank_decay (scalar f) (scalar g) ρ A B q hc
    (hT.edited_site he hπ hσ ρ A B q hc f g) M hu

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
