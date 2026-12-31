module

public import QGCT.Masking.QueryVectorPanelInterval

/-!
# Exact contextual price in the sparse active regime, including index one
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


open Tilt

variable {M : Finset (BitString j)} {E : Encoder n j} {C : Sheets E w}
    {u t : ℕ} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

set_option synthInstance.maxSize 4096

variable {N z : ℕ}
    {A : (Gal(Extension K p l / K) ⧸ H) × Fin n ≃ Fin N} {q : Mode}

open QGCT.TensorPricing
open scoped Kronecker
variable {P X Y : Type*} [PseudoMetricSpace P] [Fintype X] [Fintype Y]

/-- Binary and locally rounded bond prices both attain this minimum.
A single copy-preserving transport against the free identity works for all contexts. -/
theorem Spread.context (hT : Spread C M d k t u T)
    {s : ℕ} {x y δ : ℝ} (hE : Bundle s x ε y δ E)
    (hC : Calibrated j t u) (he : a≠b) (hπ : π ∈ decoders j (2^(j-1)) k)
    (A : Q × Fin n ≃ Fin N) (q : Mode) :
    let f := π ∘ E.write (T a)
    let g := π ∘ E.write (T b)
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (scalar f) (scalar g) U ∧
      ∀ (x y : P) (r : ℕ) (Z : Matrix X Y ℂ),
      Fits H.index r Z.rank (deficit n j w t H.index) →
      let price := dist x y *
        ((scale n j w H.index*r + Nat.clog 2 (H.index^r*Z.rank) : ℕ) : ℝ)
      IsLeast (correctionCosts h A q k f g (binaryContext x y r Z)) price ∧
        IsLeast (correctionCosts h A q k f g (wholeContext x y r Z)) price ∧
        price ∈ binaryContext x y r Z (U.val-1) := by
  obtain ⟨hs,hl,U,hu,hU,hz,hz'⟩ := hT.rank_interval h hE hC he hπ A q
  refine ⟨U,hu,hU,fun x y r Z hf => ?_⟩
  have ht := hf.grid hl ((hs.2 hz).trans hz')
  have hr := hf.grid (hT.benchmark_lower h hC he hπ hπ hz) hz'
  have hc := contextual_minimum h hs x y r Z
  rw [ht] at hc
  refine ⟨hc.1,hc.2,?_⟩
  have hv := binary_optimum_mem x y (matrixCopies (U.val-1) r ⊗ₖ Z)
  rwa [rank_kronecker,rank_matrixCopies,hr] at hv


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
