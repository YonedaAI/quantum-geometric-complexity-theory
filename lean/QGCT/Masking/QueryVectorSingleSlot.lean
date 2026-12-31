module

public import QGCT.Masking.QueryVectorAmplifiedStability
public import QGCT.Langlands.ArithmeticSingleSite

/-!
# Unit-weight sections and full tensor amplification at unit edit cost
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

theorem charge_one {x y : ℕ} : editCharge n k a b 1 1 x y ≤ x+y := by
  have hh (z : ℕ) : min 1 (n+k)*z ≤ z := (Nat.mul_le_mul_right z (min_le_left ..)).trans
    (by rw [one_mul])
  unfold editCharge
  split <;> have := hh x <;> have := hh y <;> omega

theorem Family.unit_bound (hT : Family E c k r T) (he : a ≠ b)
    (hs : activeWeight h s = 1) (ht : activeWeight h t = 1)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) (f g : BooleanFunction n) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    let D := (2^n)^(H.index-1)*(r+1-(x+y))
    D ≤ relativeLoss h s t f g ρ U ∧ D ≤ rankBudget h s t f g ρ U := by
  have hh := hT.stable_bound h s t he hπ hσ ρ A B q hc U f g
  dsimp only at hh ⊢
  rw [hs,ht] at hh
  exact ⟨le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left charge_one _)) hh.1,
    le_trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left charge_one _)) hh.2⟩

/-- Even after editing both labels, every simultaneous intertwiner
for their relative Frobenius operators has amplified distance from
every affordable permutation. No invertibility assumption is needed. -/
theorem Family.stable_isomorphism (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : Matrix V V ℂ) (f g : BooleanFunction n)
    (hU : ∀ s : CosetSection H, U * (relativeFrob h s f).val = (relativeFrob h s g).val * U) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    (2^n)^(H.index-1)*(r+1-(x+y)) ≤ 2*(U-basisMap ℂ ρ).rank := by
  obtain ⟨d,hd⟩ := exists_unitWeight h
  have hh := (hT.unit_bound h d d he hd hd hπ hσ ρ A B q hc U f g).1
  simpa [relativeLoss,hU d] using hh

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
