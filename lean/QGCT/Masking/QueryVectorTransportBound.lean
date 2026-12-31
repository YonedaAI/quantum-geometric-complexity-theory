module

public import QGCT.Masking.QueryVectorJointLoss

/-!
# Pairwise quantitative obstruction to affordable Frobenius transport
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

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)
variable {r : ℕ} {E : Encoder n j} {T : Fin (m+1) → Payload j}
    {a b : Fin (m+1)} {π σ : BooleanFunction j}

set_option synthInstance.maxSize 1024

variable {N : ℕ}

/-- A single family obstructs all choices of sections, cheap decoders,
wire permutations, and corrections to the arithmetic and Boolean data.
The inverse permutation need not have low cost. -/
theorem TransferFamily.joint_bound (hT : TransferFamily E k r T) (hn : 0<n) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) (f g : BooleanFunction n) :
    r < transferLoss h s t f g ρ U + Noise.edits (π ∘ E.write (T a)) f +
      Noise.edits (σ ∘ E.write (T b)) g := by
  obtain ⟨C,hC⟩ := capture hn A B ρ q hc
  have hh := hC.joint h s t (π ∘ E.write (T a)) (σ ∘ E.write (T b)) f g U
  rcases he.lt_or_gt with h'|h'
  · exact ((hT.separate h').errors hσ hπ.2 C false).trans_le hh.2
  exact ((hT.separate h').errors hπ hσ.2 C true).trans_le hh.1

theorem TransferFamily.transport_bound (hT : TransferFamily E k r T) (hn : 0<n) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) (U : Matrix V V ℂ) :
    r < transferLoss h s t (π ∘ E.write (T a)) (σ ∘ E.write (T b)) ρ U := by
  simpa [Noise.edits] using hT.joint_bound h s t hn he hπ hσ ρ A B q hc U
    (π ∘ E.write (T a)) (σ ∘ E.write (T b))

theorem TransferFamily.permutation_bound (hT : TransferFamily E k r T) (hn : 0<n) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) :
    r < (basisMap ℂ ρ * (probeFrob h s (π ∘ E.write (T a))).val -
      (probeFrob h t (σ ∘ E.write (T b))).val * basisMap ℂ ρ).rank := by
  simpa [transferLoss] using hT.transport_bound h s t hn he hπ hσ ρ A B q hc (basisMap ℂ ρ)

theorem TransferFamily.exact_bound (hT : TransferFamily E k r T) (hn : 0<n) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ)
    (hU : U * (probeFrob h s (π ∘ E.write (T a))).val =
      (probeFrob h t (σ ∘ E.write (T b))).val * U) :
    r < 2*(U - basisMap ℂ ρ).rank := by
  simpa [transferLoss,hU] using hT.transport_bound h s t hn he hπ hσ ρ A B q hc U

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
