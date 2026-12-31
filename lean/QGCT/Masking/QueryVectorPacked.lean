module

public import QGCT.Masking.QueryVectorDefect

/-!
# Shared gate and submodular prices of transporting tensor-row labels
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

variable {N r : ℕ}

theorem restriction_price (i : I) (a b : I × Fin n ≃ Fin N)
    (π : Equiv.Perm (I → BitString n)) :
    maximumPrice (coordinates (constantPart i π)) ≤
      maximumPrice (coordinates (packedPermutation a b π)) := by
  let φ : BitString n → BitString N := fun x j => x (a.symm j).2
  let F := packedPermutation a b π
  have hu : coordinates (constantPart i π) ⊆ inputs n ∪ coordinates (F ∘ φ) := by
    rintro _ ⟨j,rfl⟩
    exact Or.inr ⟨b (i,j),by funext x;simp [F,φ,packedPermutation,constantPart]⟩
  have hf : poolCost (coordinates φ) = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply le_trans _ (optimalPrice n).free.le
    apply (optimalPrice n).mono
    rintro _ ⟨j,rfl⟩
    exact ⟨(a.symm j).2,rfl⟩
  have hh := maximum_substitution φ (coordinates F)
  rw [coords_comp] at hh
  exact (maximum_inputs hu).trans (hh.trans ((add_le_add_left (maximum_cost _) _).trans_eq
    (by rw [hf];simp [F])))

theorem restriction_cost (i : I) (a b : I × Fin n ≃ Fin N)
    (π : Equiv.Perm (I → BitString n)) (q : Mode) :
    Mode.prices.cost (coordinates (constantPart i π)) ≤
      q.cost (coordinates (packedPermutation a b π)) :=
  Nat.ceil_le.mpr ((restriction_price i a b π).trans (q.price_le _))

/-- For the hard-to-easy direction there is no factor depending on
the number of tensor slots. Both cost modes are measured on the
original packed permutation, with any choice of input and output order. -/
theorem packed_lower {f g : BooleanFunction n} (hf : HardBall f k k r)
    (π : Equiv.Perm (Q → BitString n)) (a b : Q × Fin n ≃ Fin N)
    (U : Matrix (Q → BitString n) (Q → BitString n) ℂ) (q z : Mode)
    (hc : q.cost (coordinates (packedPermutation a b π)) + z.scalar g ≤ k) :
    r < 2*(U * (probeFrob h s f).val - (probeFrob h t g).val * U).rank +
      4*(U-basisMap ℂ π).rank := by
  let i : Q := QuotientGroup.mk 1
  by_contra! he
  have hd := (approximate_errors h s t f g π i U).trans he
  have hh := hf (origin n) false (g ∘ constantPart i π)
  rw [show Variant f (origin n) false = f by funext x;simp [Variant]] at hh
  apply (hh hd).2.not_ge
  apply le_trans _ (Nat.cast_le (α:=ℝ) |>.mpr hc)
  rw [Nat.cast_add]
  exact (maximum_singleton _ _).trans (add_le_add
    ((restriction_price _ a b _).trans (q.price_le _)) (z.price_le _))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
