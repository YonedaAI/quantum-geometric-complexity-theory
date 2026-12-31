module

public import QGCT.Masking.QueryVectorCostWindow

/-!
# One copy-preserving witness achieves every contextual optimum in the window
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

variable {v : ℝ} {d₀ r₀ u : ℕ}

/-- One U works across all affordable context ranks, powers and physical
site choices. In each case the reference permutation is the identity. -/
theorem Family.context_witness (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {f g : BooleanFunction n} (e : Equiv.Perm (BitString n)) (hm : ∀ x, f x = g (e x))
    (hw : Window n r₀ v d₀) (hd : k+d₀≤H.index)
    (hx : r₀ + Noise.edits (π ∘ E.write (T a)) f + Noise.edits (σ ∘ E.write (T b)) g ≤ r) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (scalar f) (scalar g) U ∧
      ∀ u w : ℕ, 0<w → (u:ℝ)*w ≤ v^(H.index-k) →
        Nat.clog 2 ((U.val-1).rank^u*w) = (n*H.index-1)*u + Nat.clog 2 w := by
  obtain ⟨U,hc,hU,hr⟩ := binary_optimum h e hm
  let A := Fintype.equivFin (Q × Fin n)
  have hz : (U.val - 1).rank ∈ benchmark h A Mode.gates k f g := by
    refine ⟨U,1,A,hU,by rw [identity_free];omega,?_⟩
    change (U.val - basisMap ℂ id).rank = _
    rw [basisMap_id]
  exact ⟨U,hc,hU,fun _ _ hp hv => hT.rounded h he hπ hσ hz
    (hr.trans_le (Nat.sub_le ..)) hw hd hx hp hv⟩

variable [Fintype X] [Fintype Y]

theorem Family.common_price {x y δ : ℝ} (hT : Family E c k r T)
    (hE : Bundle d x ε y δ E) (he : a ≠ b) (hπ : π ∈ decoders j (2^(j-1)) k)
    (hw : Window n r v d₀) (hd : k+d₀≤H.index)
    (A : Q × Fin n ≃ Fin N) (q : Mode) (x y : P) (Z : Matrix X Y ℂ)
    (hp : 0<Z.rank) (hv : (u:ℝ)*Z.rank ≤ v^(H.index-k)) :
    let f := π ∘ E.write (T a)
    let g := π ∘ E.write (T b)
    let C := dist x y * (((n*H.index-1)*u + Nat.clog 2 Z.rank : ℕ) : ℝ)
    IsLeast (correctionCosts h A q k f g (binaryContext x y u Z)) C ∧
      IsLeast (correctionCosts h A q k f g (wholeContext x y u Z)) C ∧
      ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (scalar f) (scalar g) U ∧
        C ∈ binaryContext x y u Z (U.val-1) := by
  obtain ⟨e,hh⟩ := (hE.pairwise (T a) (T b)).synchronous 1 (by decide) (fun _ => origin n)
  let f := π ∘ E.write (T a)
  let g := π ∘ E.write (T b)
  have hm (z) : f z = g (e z) := by
    apply congrArg π
    simpa only [shift_comm _ (origin n),shift_origin] using hh z 0
  have ht := hT.context_price h he hπ hπ e hm hw hd (by simp [f,g,Noise.edits])
    A q x y Z hp hv
  obtain ⟨U,hc,hU,hr⟩ := hT.context_witness h he hπ hπ e hm hw hd (by simp [f,g,Noise.edits])
  refine ⟨ht.1,ht.2,U,hc,hU,?_⟩
  have hu := binary_optimum_mem x y (matrixCopies (U.val-1) u ⊗ₖ Z)
  rwa [rank_kronecker,rank_matrixCopies,hr u Z.rank hp hv] at hu

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
