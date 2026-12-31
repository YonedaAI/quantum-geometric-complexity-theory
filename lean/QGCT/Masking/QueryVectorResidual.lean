module

public import QGCT.Masking.QueryVectorDistanceLaw
public import QGCT.TensorPricing.GraphRates

/-!
# Least network cost with free row errors and a prescribed auxiliary column space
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
open QGCT.TensorPricing

variable {X : Type*} [PseudoMetricSpace X] (s t : X)

section Rates

variable {R I J L : Type*} [Field R] [Fintype I] [Fintype J] [Fintype L]
    {M M' : Matrix I J R} {N N' : Matrix I L R} {r : ℕ}

/-- We charge only for the residual matrix. Joint edits on up to `r`
rows of the data and auxiliary matrices and arbitrary linear combinations
of the auxiliary columns are free. The network may use arbitrary additional vertices. -/
def residual (s t : X) (r : ℕ) (M : Matrix I J R) (N : Matrix I L R) : Set ℝ :=
  {p | ∃ (M' : Matrix I J R) (N' : Matrix I L R) (D : Matrix L J R),
    #{x | M x ≠ M' x ∨ N x ≠ N' x} ≤ r ∧ p ∈ networkPrices s t (M'+N'*D)}

theorem residual_upper (r : ℕ) (M : Matrix I J R) (N : Matrix I L R) :
    twoSitePrice s t M ∈ residual s t r M N := by
  refine ⟨M,N,0,by simp,?_⟩
  simpa using (optimal_networkPrice s t M).1

theorem residual_zero (r : ℕ) (N : Matrix I L R) :
    IsLeast (residual s t r (0 : Matrix I J R) N) 0 := by
  constructor
  · simpa [twoSitePrice,bits] using residual_upper s t r (0 : Matrix I J R) N
  rintro p ⟨M',N',D,_,hp⟩
  exact (mul_nonneg dist_nonneg (bits_nonneg _)).trans
    ((optimal_networkPrice s t (M' + N' * D)).2 hp)

theorem IndependentMod.price (h : IndependentMod M N) (D : Matrix L J R) :
    IsLeast (networkPrices s t (M+N*D)) (dist s t * bits (Fintype.card J)) ∧
    IsLeast (networkPrices s t ((M+N*D).fromCols N))
      (dist s t * bits (Fintype.card J + N.rank)) := by
  have he := h.correct D
  simpa only [twoSitePrice,he.full,he.joint] using
    And.intro (optimal_networkPrice s t (M+N*D)) (optimal_networkPrice s t ((M+N*D).fromCols N))

theorem DistanceMod.optimal (h : DistanceMod r M N) :
    IsLeast (residual s t r M N) (dist s t * bits (Fintype.card J)) := by
  constructor
  · simpa only [twoSitePrice,h.independent.full] using residual_upper s t r M N
  rintro p ⟨M',N',D,he,hp⟩
  exact ((h.corrupt he).price s t D).1.2 hp

end Rates

theorem binary_add (F G : BitString n → BitString j) :
    binary (add F G) = binary F - binary G := by
  have hh (a b : Bool) : bit (b ^^ a) = bit a - bit b := by decide +revert
  ext x i
  exact hh (F x i) (G x i)

theorem positive_price (he : 0 < dist s t) (hj : 2 ≤ j) :
    0 < dist s t * bits j := by
  have hh := bits_strict (by decide : 0<1) (show 1<j from hj)
  exact mul_pos he (by simpa [bits] using hh)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
