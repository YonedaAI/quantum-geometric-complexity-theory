module

public import QGCT.Masking.QueryVectorPhaseStability

/-!
# Stability of both Frobenius bounds under edits on either side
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


variable {N r c : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
set_option synthInstance.maxSize 2048

/-- The later table is charged once per edit. The earlier table is
charged at most the minimum of its active weight and n+k per edit. -/
theorem Family.stable_bound (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) (f g : BooleanFunction n) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    let e := editCharge n k a b (activeWeight h s) (activeWeight h t) x y
    let D := (2^n)^(H.index-1)*(r+1-e)
    D ≤ relativeLoss h s t f g ρ U ∧ D ≤ rankBudget h s t f g ρ U := by
  have hh := hT.phase_stable he hπ hσ ρ A B q hc
    (activeSlots_nonempty h s) (activeSlots_nonempty h t) f g
  dsimp only at hh ⊢
  rw [Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  rw [Subsingleton.elim (fun a b : Q => Classical.propDecidable (a=b))
    (inferInstance : DecidableEq Q)] at hh
  rw [Nat.mul_sub,← transferLoss_rank]
  have hu := phase_loss h s t f g ρ U
  exact ⟨(Nat.sub_le_iff_le_add.mpr hh).trans hu.1,
    (Nat.sub_le_iff_le_add.mpr hh).trans hu.2⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
