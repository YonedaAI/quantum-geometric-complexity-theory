module

public import QGCT.Quantum.Communication

/-!
# One-way protocols from a shared state and Alice's local isometry

The shared pure state is given by its columns in Bob's basis. The state can
have arbitrary Schmidt rank. Alice applies a local isometry depending on her
input, sends register `M`, and keeps register `A`. We prove normalization and
the fixed-marginal property directly from the joint amplitudes.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate
open Cslib.Quantum (POVM)

namespace QGCT.Quantum

variable {A M B E : Type*} [Fintype A] [Fintype M] [Fintype B] [Fintype E]

/-- Entries of the post-encoding state indexed first by Alice's retained label. -/
def entangledBranches (ψ : B → EuclideanSpace ℂ E)
    (U : EuclideanSpace ℂ E →ₗᵢ[ℂ] EuclideanSpace ℂ (A × M)) (a : A) :
    EuclideanSpace ℂ (M × B) :=
  WithLp.toLp 2 fun u => U (ψ u.2) (a, u.1)

theorem entangledBranches_norm (ψ : B → EuclideanSpace ℂ E)
    (U : EuclideanSpace ℂ E →ₗᵢ[ℂ] EuclideanSpace ℂ (A × M)) :
    ∑ a, ‖entangledBranches ψ U a‖ ^ 2 = ∑ b, ‖ψ b‖ ^ 2 := by
  calc
    _ = ∑ b, ∑ a, ∑ m, ‖U (ψ b) (a, m)‖ ^ 2 := by
      simp_rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      change (∑ a, ∑ m, ∑ b, ‖U (ψ b) (a, m)‖ ^ 2) = _
      rw [sum_comm (s := (univ : Finset B))]
      exact sum_congr rfl fun a _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← LinearIsometry.norm_map U (ψ b), EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

theorem entangledBranches_marginal (ψ : B → EuclideanSpace ℂ E)
    (U : EuclideanSpace ℂ E →ₗᵢ[ℂ] EuclideanSpace ℂ (A × M)) (v : EuclideanSpace ℂ B) :
    marginalWeight (entangledBranches ψ U) v = ‖∑ b, conj (v b) • ψ b‖ ^ 2 := by
  rw [← LinearIsometry.norm_map U, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    marginalWeight, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => ?_
  rw [PiLp.inner_apply, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  congr 2
  refine sum_congr rfl fun b _ => ?_
  rw [RCLike.inner_apply, map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- An explicit shared-state realization of the communication model. -/
def OneWay.ofEntangled {X Y : Type*} [DecidableEq M] [DecidableEq B]
    (ψ : B → EuclideanSpace ℂ E) (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (encode : X → EuclideanSpace ℂ E →ₗᵢ[ℂ] EuclideanSpace ℂ (A × M))
    (measure : Y → POVM Bool (M × B)) : OneWay X Y A M B where
  send x := entangledBranches ψ (encode x)
  normalized x := (entangledBranches_norm ψ (encode x)).trans hψ
  privateFixed _ _ v := by rw [entangledBranches_marginal, entangledBranches_marginal]
  measure := measure

end QGCT.Quantum
