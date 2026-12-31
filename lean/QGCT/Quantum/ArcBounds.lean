module

public import QGCT.Quantum.ArcIndex
public import QGCT.Quantum.DAGFeedback
public import QGCT.Quantum.CommunicationRandomAccess

/-!
# Quantum messages and circuit cuts for all balanced arc partitions

Every balanced partition of the nondiagonal coordinates of a directed
Hamiltonian graph has a quadratic one-way communication lower bound.
A Boolean DAG may send wire values in both directions. Its outgoing
reply tables still need quadratic total capacity.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {m b : ℕ} {D : Finset (Fin (m * m))}
  {A M B : Type*} [Fintype A] [Fintype M] [Fintype B] [DecidableEq M] [DecidableEq B]

/-- Arbitrary prior entanglement is allowed, including private registers
much larger than the message. The second bound refines the first for small
private registers. -/
theorem hamiltonian_arc_packing {P : SplitProtocol D A M B}
    (hP : P.Exact (splitRelation D (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m) :
    ∃ k, m ^ 2 ≤ 1600 * k ∧
      2 ^ k ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card B) := by
  obtain ⟨k, hk, he⟩ := ArcCut.balanced_index hD hm
  obtain ⟨x, y, h⟩ := he.restrict
  have hinj : Function.Injective (fun d => splitRelation D (directedHamiltonian m) (x d)) := by
    intro d e hde
    funext i
    exact (h d i).symm.trans ((congrFun hde (y i)).trans (h e i))
  refine ⟨k, hk, ?_⟩
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hP.row_packing x hinj

/-- Quadratic exact quantum communication on every balanced arc cut. -/
theorem hamiltonian_arc_qubits {P : SplitProtocol D A (BitString b) B}
    (hP : P.Exact (splitRelation D (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m) :
    m ^ 2 ≤ 3200 * b := by
  obtain ⟨k, hk, he⟩ := hamiltonian_arc_packing hP hD hm
  have h := he.trans (min_le_left _ _)
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul] at h
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  omega

/-- Quadratic quantum communication also holds with error probability 1/3,
uniformly over balanced arc partitions. -/
theorem hamiltonian_arc_bounded_error_qubits {P : SplitProtocol D A (BitString b) B}
    (hP : P.ComputesWithError (splitRelation D (directedHamiltonian m)) (1 / 3))
    (hD : Balanced D) (hm : 32 ≤ m) : m ^ 2 ≤ 57600 * b := by
  obtain ⟨k, hk, he⟩ := ArcCut.balanced_index hD hm
  obtain ⟨x, y, h⟩ := he.restrict
  have hb := hP.access_bound x y h
  rw [Fintype.card_fin] at hb
  omega

namespace DAGCut

variable {σ : Signature} {C : Circuit σ (m * m) 1} {I : Interpretation σ Bool}

/-- The sum charges each outgoing wire only for the remote wires that
actually reach its local computation. No restriction on feedback is imposed. -/
theorem hamiltonian_arc_feedback (K : DAGCut C D)
    (hc : C.Computes I (single (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m) :
    m ^ 2 ≤ 1600 * K.tableBits := by
  obtain ⟨k, hk, he⟩ := ArcCut.balanced_index hD hm
  obtain ⟨x, y, h⟩ := he.restrict
  have hb := K.index_le hc x y h
  rw [Fintype.card_fin] at hb
  exact hk.trans (Nat.mul_le_mul_left _ hb)

theorem hamiltonian_arc_local_bandwidth (K : DAGCut C D)
    (hc : C.Computes I (single (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m)
    {r : ℕ} (hr : ∀ w ∈ K.ports true, (K.feedback w).card ≤ r) :
    m ^ 2 ≤ 1600 * ((K.ports true).card * 2 ^ r) :=
  (K.hamiltonian_arc_feedback hc hD hm).trans (Nat.mul_le_mul_left _ (K.tableBits_le hr))

theorem hamiltonian_arc_bandwidth (K : DAGCut C D)
    (hc : C.Computes I (single (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m) :
    m ^ 2 ≤ 1600 * ((K.ports true).card * 2 ^ (K.ports false).card) :=
  (K.hamiltonian_arc_feedback hc hD hm).trans (Nat.mul_le_mul_left _ K.tableBits_le_bandwidth)

theorem hamiltonian_arc_one_way (K : DAGCut C D)
    (hc : C.Computes I (single (directedHamiltonian m))) (hD : Balanced D) (hm : 32 ≤ m)
    (h0 : K.ports false = ∅) : m ^ 2 ≤ 1600 * (K.ports true).card := by
  simpa [h0] using K.hamiltonian_arc_bandwidth hc hD hm

end DAGCut

end QGCT.Quantum
