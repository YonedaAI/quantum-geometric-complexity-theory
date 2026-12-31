module

public import QGCT.Quantum.BondRank
public import QGCT.Quantum.TokenRank

/-!
# Bond dimension for computing Hamiltonicity

An arbitrary finite contraction over a field may return a different
nonzero value on every non-Hamiltonian graph. Its zero set alone forces
large crossing dimension. For a contraction returning the decision bit
itself, subtracting the scalar one costs at most one additional rank.
-/

@[expose] public section

noncomputable section

open Matrix Finset Cslib QGCT.BooleanSemantics
open Cslib.BitString (bitVal)

namespace QGCT.Quantum.TensorCut.Network

variable {m k : ℕ} {S : Finset (Fin (m*m))}
    {K V E : Type*} {D : E → Type*} [Field K] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [∀ e, Fintype (D e)]
    (N : Network K (BitString (m*m)) V E D) (W : Finset V) (hW : N.Respects W (mix S))

include hW

theorem zero_set (h : Token.EmbedsIntersection S k)
    (hf : ∀ x, N.value x = 0 ↔ directedHamiltonian m x = true) :
    2^k ≤ N.dimension W := by
  apply le_trans _ (N.rank_le W hW)
  exact h.support_rank _ (fun _ _ => hf _)

theorem acceptance (h : Token.EmbedsIntersection S k)
    (hf : ∀ x, N.value x = bitVal K (directedHamiltonian m x)) :
    2^k ≤ N.dimension W + 1 := by
  have hr := N.rank_le W hW
  simp_rw [hf] at hr
  exact (h.accept_rank K).trans (Nat.add_le_add_right hr 1)

theorem balanced_dimension (hm : 32 ≤ m) (hS : Balanced S)
    (hf : ∀ x, N.value x = 0 ↔ directedHamiltonian m x = true) :
    2^(m*m) ≤ (N.dimension W)^64 := by
  obtain ⟨k,hk,h⟩ := Token.balanced hS hm
  apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (N.zero_set W hW h hf) _

theorem bond_bound (hm : 32 ≤ m) (q : E → ℕ) (hq : ∀ e, Fintype.card (D e) ≤ 2^q e)
    (hf : ∀ x, N.value x = 0 ↔ directedHamiltonian m x = true) :
    Token.small S ≤ 31*N.capacity W q := by
  obtain ⟨k,hk,h⟩ := Token.embeds S hm
  have hr := (N.zero_set W hW h hf).trans (N.dimension_le W q hq)
  exact hk.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hr))

theorem binary_bound (hm : 32 ≤ m) (q : E → ℕ) (hq : ∀ e, Fintype.card (D e) ≤ 2^q e)
    (hf : ∀ x, N.value x = bitVal K (directedHamiltonian m x)) :
    Token.small S ≤ 31*(N.capacity W q + 1) := by
  obtain ⟨k,hk,h⟩ := Token.embeds S hm
  have hr := (N.acceptance W hW h hf).trans (Nat.add_le_add_right (N.dimension_le W q hq) 1)
  have h' : 2^k ≤ 2^(N.capacity W q + 1) := by
    rw [pow_succ]
    have : 0 < 2^(N.capacity W q) := by positivity
    omega
  exact hk.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h'))

end QGCT.Quantum.TensorCut.Network
