module

public import QGCT.Quantum.Interactive
public import QGCT.Quantum.TokenRank

/-!
# Exact interactive quantum communication for directed Hamiltonicity

The sent registers may travel in either direction, and the parties
may start with any finite input-independent shared ensemble. A rank
bound for exact rejection gives a lower bound proportional to the
smaller number of nonloop arcs held by either party.
-/

@[expose] public section

noncomputable section

open Matrix Finset Cslib QGCT.BooleanSemantics QGCT.Quantum.TensorCut
open scoped ComplexOrder

namespace QGCT.Quantum.Token

variable {m q k : ℕ} {D : Finset (Fin (m*m))}
    {A B C R J : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype R] [Fintype J]
    [DecidableEq R]
    {F : BitString (m*m) → BitString (m*m) → Matrix A B ℂ → Matrix C R ℂ}
    (hp : Protocol q F)
    (M : J → Matrix A B ℂ) (hn : ∑ j, mass (M j) = 1)
    (E : BitString (m*m) → Matrix R R ℂ)
    (hE : ∀ y, (E y).PosSemidef ∧ (1-E y).PosSemidef)
    (hc : ∀ x y, ∑ j, rightBorn (F x y (M j)) (E y) =
      if directedHamiltonian m (mix D x y) then 1 else 0)

include hp hn hE hc

theorem EmbedsIntersection.interactive (h : EmbedsIntersection D k) : k ≤ 2*q := by
  have hr := (hp.exact_ranks M hn E hE (fun x y => directedHamiltonian m (mix D x y)) hc).2
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((h.reject_rank ℂ).trans hr)

theorem interactive_qubits (hm : 32 ≤ m) : small D ≤ 62*q := by
  obtain ⟨k,hk,h⟩ := embeds D hm
  have := h.interactive hp M hn E hE hc
  omega

theorem balanced_interactive_qubits (hm : 32 ≤ m) (hD : Balanced D) : m*m ≤ 128*q := by
  obtain ⟨k,hk,h⟩ := balanced hD hm
  have := h.interactive hp M hn E hE hc
  omega

end QGCT.Quantum.Token
