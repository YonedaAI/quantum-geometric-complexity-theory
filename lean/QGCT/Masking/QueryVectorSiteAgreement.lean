module

public import QGCT.Masking.QueryVectorNormalizedRank

/-!
# Exponential all-slot disagreement for the encoded family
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

theorem Family.site_mass (hT : Family E t k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (ρ : Equiv.Perm R)
    (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) (i : I) :
    (2^n)^(Fintype.card I-1)*(r+1) ≤
      #{z | E.write (T a) (z i) ≠ E.write (T b) (ρ z i)} := by
  have hh := hT.phase_bound he hπ hπ ρ A B q hc (singleton_nonempty i) (singleton_nonempty i)
  rw [Subsingleton.elim (fun a b : I => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq I)] at hh
  apply hh.trans
  apply card_le_card
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hz).2 ?_⟩
  simp [phase,QGCT.Langlands.Arithmetic.walsh,h]

theorem Family.frequency_bound (hT : Family E t k r T) (he : a ≠ b)
    (hj : 0<j) (hk : 6*(j+1)≤k) (ρ : Equiv.Perm R)
    (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) :
    frequency (fun z => E.write (T a) ∘ z = E.write (T b) ∘ (ρ z)) ^ 2 ≤
      remainder n (r+1) ^ (Fintype.card I-k) := by
  have hπ := (Component.coord (⟨0,hj⟩ : Fin j)).mem hj le_rfl hk
  exact agreement_decay _ _ ρ A B q hc _ (remainder_nonneg ..) (remainder_le ..)
    (fun i => mass_frequency i _ (hT.site_mass he hπ ρ A B q hc i))

theorem Family.normalized {K : Type*} [Field K]
    (hT : Family E t k r T) (he : a ≠ b) (hj : 0<j) (hk : 6*(j+1)≤k) (ρ : Equiv.Perm R)
    (A B : I × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (M : Matrix R R K)
    (hu : LabelSupport (labels (E.write (T a))) (labels (E.write (T b))) M) :
    shortfall (Fintype.card R) (M - QGCT.GeometricComplexity.basisMap K ρ).rank ^ 2 ≤
      remainder n (r+1) ^ (Fintype.card I-k) := by
  have hπ := (Component.coord (⟨0,hj⟩ : Fin j)).mem hj le_rfl hk
  exact rank_decay _ _ ρ A B q hc (hT.site_mass he hπ ρ A B q hc) M hu

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
