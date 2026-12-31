module

public import QGCT.Masking.QueryVectorGLInterpolation

/-!
# Optimal correction costs throughout the spectral interpolation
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


variable {F G : BitString n → BitString j} {c : ℕ}

open QGCT.TensorPricing
open scoped Kronecker
variable {P X Y : Type*} [PseudoMetricSpace P] [Fintype X] [Fintype Y]

/-- For ranks that need not be powers of two, rounding is on the entire
tensor product, including the auxiliary context. -/
def PriceAtRank (F G : BitString n → BitString j) (U : GL V ℂ)
    (B : GL V ℂ → Prop) (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (z : ℕ) :=
  let a := dist x y * bits (z^r*Z.rank)
  let b := dist x y * Nat.clog 2 (z^r*Z.rank)
  IsLeast (avoidanceCosts h F G U B (fun M => networkPrices x y (matrixCopies M r ⊗ₖ Z))) a ∧
    IsLeast (avoidanceCosts h F G U B (binaryContext x y r Z)) b ∧
    IsLeast (avoidanceCosts h F G U B (wholeContext x y r Z)) b

theorem price_of_avoidance_rank {U : GL V ℂ} {B : GL V ℂ → Prop} {z : ℕ}
    (hz : IsLeast (avoidingRanks h F G U B) z) (hn : 0<z)
    (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (hp : 0<Z.rank) :
    PriceAtRank h F G U B x y r Z z := by
  let D := fun z : ℕ => dist x y * bits (z^r*Z.rank)
  let L := fun z : ℕ => dist x y * Nat.clog 2 (z^r*Z.rank)
  have hd (i) (hi : z ≤ i) : D z ≤ D i :=
    mul_le_mul_of_nonneg_left
      (bits_mono (by positivity) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _))) dist_nonneg
  have hl (i) (hi : z ≤ i) : L z ≤ L i :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)))) dist_nonneg
  refine ⟨avoidance_least h hz _ D hd ?_,avoidance_least h hz _ L hl ?_,
    avoidance_least h hz _ L hl ?_⟩
  · intro M
    simpa only [D,twoSitePrice,rank_kronecker,rank_matrixCopies] using
      optimal_networkPrice x y (matrixCopies M r ⊗ₖ Z)
  · intro M
    simpa only [L,binaryContext,rank_kronecker,rank_matrixCopies] using
      optimal_binaryNetworkPrice x y (matrixCopies M r ⊗ₖ Z)
  intro M
  simpa only [L,wholeContext,rank_kronecker,rank_matrixCopies] using
    optimal_wholeNetworkPrice x y (matrixCopies M r ⊗ₖ Z)

theorem uniform_spectral_price {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hf : UniformLabels F c) (hm : 0<m) (hl : 2*m≤(2^j)^H.index)
    (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (hp : 0<Z.rank) :
    PriceAtRank h F G U
      (fun B => EigenCap (U.inv*B.val) (((2:ℝ)^j)^H.index/m-1))
      x y r Z (m*c^H.index) := by
  have hc : 0<c := by
    by_contra! hc
    have hh := hf.card
    rw [Nat.eq_zero_of_le_zero hc,mul_zero] at hh
    exact (ne_of_gt Fintype.card_pos) hh
  exact price_of_avoidance_rank h (uniform_spectral_minimum h hu hf hm hl)
    (by positivity) x y r Z hp


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
