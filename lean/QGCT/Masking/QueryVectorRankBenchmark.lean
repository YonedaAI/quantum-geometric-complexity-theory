module

public import QGCT.Masking.QueryVectorEditedSites

/-!
# Optimal rank displacement from an affordable permutation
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

/-- Fix an input wiring order. The output order is arbitrary. All GL
isomorphisms uniform in the sections are admitted, without a copy constraint. -/
def benchmark (A : Q × Fin n ≃ Fin N) (q : Mode) (k : ℕ)
    (f g : BooleanFunction n) : Set ℕ :=
  {z | ∃ (U : GL V ℂ) (ρ : Equiv.Perm V) (B : Q × Fin n ≃ Fin N),
    UniformTransport h (scalar f) (scalar g) U ∧
      q.cost (coordinates (packedPermutation A B ρ)) ≤ k ∧
      (U.val-basisMap ℂ ρ).rank = z}

theorem identity_free (A : I × Fin n ≃ Fin N) (q : Mode) :
    q.cost (coordinates (packedPermutation A A 1)) = 0 := by
  have he : packedPermutation A A 1 = id := by funext x i;simp [packedPermutation]
  rw [he,show coordinates (id : BitString N → BitString N) = inputs N from rfl]
  have hh : poolCost (inputs (U:=Bool) N) = 0 := (optimalPrice N).free
  cases q with
  | gates => exact hh
  | prices =>
    apply Nat.eq_zero_of_le_zero
    apply Nat.ceil_le.mpr
    exact (maximum_cost _).trans (by rw [hh])

theorem benchmark_witness {f g : BooleanFunction n} (e : Equiv.Perm (BitString n))
    (he : ∀ x, f x = g (e x)) (A : Q × Fin n ≃ Fin N) (q : Mode) (k : ℕ) :
    ∃ z ∈ benchmark h A q k f g,
      2*z = (2^n)^H.index - (2^n-Noise.edits f g)^H.index := by
  obtain ⟨U,_,hU,hr⟩ := binary_optimum h e he
  refine ⟨_,⟨U,1,A,hU,by rw [identity_free];omega,rfl⟩,?_⟩
  change 2*(U.val - basisMap ℂ id).rank = _
  rw [basisMap_id]
  exact hr

theorem Family.benchmark_lower (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {A : Q × Fin n ≃ Fin N} {q : Mode} {f g : BooleanFunction n} {z : ℕ}
    (hz : z ∈ benchmark h A q k f g) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    shortfall ((2^n)^H.index) z ^ 2 ≤ remainder n (r+1-(x+y)) ^ (H.index-k) := by
  obtain ⟨U,ρ,B,hU,hc,rfl⟩ := hz
  have hh := hT.edited_normalized he hπ hσ ρ A B q hc f g U.val (label_support h hU)
  rw [Fintype.card_fun,rows,Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  exact hh

theorem Family.benchmark_bounds (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {f g : BooleanFunction n} (e : Equiv.Perm (BitString n)) (hm : ∀ x, f x = g (e x))
    (A : Q × Fin n ≃ Fin N) (q : Mode) :
    let x := Noise.edits (π ∘ E.write (T a)) f
    let y := Noise.edits (σ ∘ E.write (T b)) g
    let z := sInf (benchmark h A q k f g)
    z ∈ benchmark h A q k f g ∧
      shortfall ((2^n)^H.index) z ^ 2 ≤ remainder n (r+1-(x+y)) ^ (H.index-k) ∧
      2*z ≤ (2^n)^H.index - (2^n-Noise.edits f g)^H.index := by
  obtain ⟨z,hz,ht⟩ := benchmark_witness h e hm A q k
  have hs := Nat.sInf_mem (show (benchmark h A q k f g).Nonempty from ⟨z,hz⟩)
  exact ⟨hs,hT.benchmark_lower h he hπ hσ hs,
    (Nat.mul_le_mul_left _ (Nat.sInf_le hz)).trans_eq ht⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
