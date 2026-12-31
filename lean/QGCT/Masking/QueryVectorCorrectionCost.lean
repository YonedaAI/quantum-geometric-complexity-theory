module

public import QGCT.Masking.QueryVectorRoundingWindow
public import QGCT.TensorPricing.GraphPower

/-!
# Pricing an arithmetic basis correction on an arbitrary tensor network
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


open QGCT.TensorPricing
open scoped Kronecker

variable {P X Y : Type*} [PseudoMetricSpace P]
    {N c r d : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

/-- All prices of a correction U−P between a uniform arithmetic transport
U and an affordable permutation P. The price model C can include a tensor
power, an auxiliary matrix and arbitrary internal network vertices. -/
def correctionCosts (A : Q × Fin n ≃ Fin N) (q : Mode) (k : ℕ)
    (f g : BooleanFunction n) (C : Matrix V V ℂ → Set ℝ) : Set ℝ :=
  {v | ∃ (U : GL V ℂ) (ρ : Equiv.Perm V) (B : Q × Fin n ≃ Fin N),
    UniformTransport h (scalar f) (scalar g) U ∧
      q.cost (coordinates (packedPermutation A B ρ)) ≤ k ∧
      v ∈ C (U.val-basisMap ℂ ρ)}

theorem correction_least {A : Q × Fin n ≃ Fin N} {q : Mode}
    {f g : BooleanFunction n} {z : ℕ} (hz : IsLeast (benchmark h A q k f g) z)
    (C : Matrix V V ℂ → Set ℝ) (D : ℕ → ℝ) (hd : Monotone D)
    (hc : ∀ M, IsLeast (C M) (D M.rank)) :
    IsLeast (correctionCosts h A q k f g C) (D z) := by
  constructor
  · obtain ⟨U,ρ,B,hU,hρ,rfl⟩ := hz.1
    exact ⟨U,ρ,B,hU,hρ,(hc _).1⟩
  rintro _ ⟨U,ρ,B,hU,hρ,hm⟩
  exact (hd (hz.2 (show _ ∈ benchmark h A q k f g from
    ⟨U,ρ,B,hU,hρ,rfl⟩))).trans ((hc _).2 hm)

def binaryContext (x y : P) (u : ℕ) (Z : Matrix X Y ℂ) (M : Matrix V V ℂ) :=
  binaryNetworkPrices x y (matrixCopies M u ⊗ₖ Z)

def wholeContext (x y : P) (u : ℕ) (Z : Matrix X Y ℂ) (M : Matrix V V ℂ) :=
  wholeNetworkPrices x y (matrixCopies M u ⊗ₖ Z)

variable [Fintype X] [Fintype Y]

theorem contextual_minimum {A : Q × Fin n ≃ Fin N} {q : Mode}
    {f g : BooleanFunction n} {z : ℕ} (hz : IsLeast (benchmark h A q k f g) z)
    (x y : P) (u : ℕ) (Z : Matrix X Y ℂ) :
    let v := dist x y * Nat.clog 2 (z^u*Z.rank)
    IsLeast (correctionCosts h A q k f g (binaryContext x y u Z)) v ∧
      IsLeast (correctionCosts h A q k f g (wholeContext x y u Z)) v := by
  let D := fun z : ℕ => dist x y * Nat.clog 2 (z^u*Z.rank)
  have hd : Monotone D := by
    intro i j he
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)))) dist_nonneg
  constructor
  · apply correction_least h hz _ D hd
    intro M
    simpa only [D,binaryContext,rank_kronecker,rank_matrixCopies] using
      optimal_binaryNetworkPrice x y (matrixCopies M u ⊗ₖ Z)
  apply correction_least h hz _ D hd
  intro M
  simpa only [D,wholeContext,rank_kronecker,rank_matrixCopies] using
    optimal_wholeNetworkPrice x y (matrixCopies M u ⊗ₖ Z)

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
