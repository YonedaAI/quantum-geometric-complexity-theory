module

public import QGCT.Masking.QueryVectorGLAlignment

/-!
# Pricing a reference that vanishes at every arithmetic label match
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

variable {P X Y : Type*} [PseudoMetricSpace P] [Fintype X] [Fintype Y]
  {F G : BitString n → BitString j}

def avoidanceCosts (F G : BitString n → BitString j) (U : GL V ℂ)
    (P : GL V ℂ → Prop) (C : Matrix V V ℂ → Set ℝ) : Set ℝ :=
  {r | ∃ B : GL V ℂ, Avoids (labels F) (labels G) B.val ∧
    ParallelToUnsigned h B ∧ P B ∧ r ∈ C (U.val-B.val)}

theorem avoidance_least {U : GL V ℂ} {B : GL V ℂ → Prop} {z : ℕ}
    (hz : IsLeast (avoidingRanks h F G U B) z)
    (C : Matrix V V ℂ → Set ℝ) (D : ℕ → ℝ)
    (hd : ∀ i, z ≤ i → D z ≤ D i)
    (hc : ∀ M, IsLeast (C M) (D M.rank)) :
    IsLeast (avoidanceCosts h F G U B C) (D z) := by
  constructor
  · obtain ⟨A,ha,hs,hb,rfl⟩ := hz.1
    exact ⟨A,ha,hs,hb,(hc _).1⟩
  rintro _ ⟨A,ha,hs,hb,hm⟩
  exact (hd _ (hz.2 (show _ ∈ avoidingRanks h F G U B from
    ⟨A,ha,hs,hb,rfl⟩))).trans ((hc _).2 hm)

def PriceAt (F G : BitString n → BitString j) (U : GL V ℂ)
    (B : GL V ℂ → Prop) (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (e : ℕ) :=
  let p := dist x y * ((e:ℝ)*r + bits Z.rank)
  let q := dist x y * ((e*r + Nat.clog 2 Z.rank : ℕ):ℝ)
  IsLeast (avoidanceCosts h F G U B (fun M => networkPrices x y (matrixCopies M r ⊗ₖ Z))) p ∧
    IsLeast (avoidanceCosts h F G U B (binaryContext x y r Z)) q ∧
    IsLeast (avoidanceCosts h F G U B (wholeContext x y r Z)) q

theorem avoidance_context {U : GL V ℂ} {B : GL V ℂ → Prop}
    (hz : IsLeast (avoidingRanks h F G U B) (2^m))
    (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (hp : 0<Z.rank) :
    PriceAt h F G U B x y r Z m := by
  let D := fun z : ℕ => dist x y * bits (z^r*Z.rank)
  let L := fun z : ℕ => dist x y * Nat.clog 2 (z^r*Z.rank)
  have hd (i) (hi : 2^m ≤ i) : D (2^m) ≤ D i :=
    mul_le_mul_of_nonneg_left
      (bits_mono (by positivity) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _))) dist_nonneg
  have hl (i) (hi : 2^m ≤ i) : L (2^m) ≤ L i :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.clog_mono_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hi _)))) dist_nonneg
  have he : D (2^m) = dist x y * ((m:ℝ)*r+bits Z.rank) := by
    unfold D
    rw [bits_mul (by positivity) hp,bits_pow,bits_pow,bits_two]
    ring
  have ht : L (2^m) = dist x y * ((m*r+Nat.clog 2 Z.rank:ℕ):ℝ) := by
    have hv := stable_clog (m:=m) (a:=r) le_rfl hp
      (by simp [shortfall,pow_succ'])
    unfold L
    rw [hv]
  unfold PriceAt
  rw [← he,← ht]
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

theorem uniform_price_gap {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hc : PreservesCopy U.val) (hf : UniformLabels F (2^(n-j))) (hj : 0<j) (hn : j≤n)
    (x y : P) (r : ℕ) (Z : Matrix X Y ℂ) (hp : 0<Z.rank) :
    PriceAt h F G U (fun _ => True) x y r Z ((n-j)*H.index) ∧
      PriceAt h F G U (fun B => PreservesCopy B.val) x y r Z (n*H.index-1) := by
  obtain ⟨ha,hb⟩ := uniform_gap h hu hc hf hj hn
  exact ⟨avoidance_context h ha x y r Z hp,avoidance_context h hb x y r Z hp⟩


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
