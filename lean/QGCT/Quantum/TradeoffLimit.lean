module

public import QGCT.Quantum.OverTwo

/-!
# Sharpness of the two numerical elimination inequalities

Viewed as constraints on numbers, the chain and triple estimates permit
the ratio 8470/4232 at arbitrarily large orders. This holds for all
admissible parameters at once, before combining the inequalities. The
numerical witnesses do not construct circuits of the corresponding size.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.BooleanSemantics

namespace QGCT.Quantum

/-- Retain the rich-input count d independently of the choice of k.
The number q of disjoint triples may depend on k. -/
def EliminationEstimates (m M d : ℕ) : Prop :=
  d ≤ m*(m-1) ∧ 70*(m*m) ≤ 32*M + 70*d + 1510*m + 96 ∧
  ∀ k : ℕ, 1 ≤ k → 60*k+50 ≤ m → ∃ q : ℕ, d ≤ 60*q ∧
    (2*k+1)*(m*m) + (k+2)*q ≤ (k+1)*(M+2) + (2*k+1)*((14*k+12)*m)

theorem hamiltonian_estimates {m : ℕ} (hm : 48 ≤ m) {C : Circuit signature (m*m) 1}
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    ∃ d, EliminationEstimates m C.size d := by
  obtain ⟨C',hn,hsize,h,_⟩ := C.exists_noDeadGates
  have hc' : C'.Computes interpretation (single (directedHamiltonian m)) :=
    fun x => (h interpretation x).trans (hc x)
  obtain ⟨D,hd,hr,hchain⟩ := Triples.chain_tradeoff hm hn hc'
  have hu := Finset.card_le_card hd
  rw [card_arcInputs] at hu
  refine ⟨D.card,hu,by omega,fun k hk hk' => ?_⟩
  obtain ⟨q,hq,he⟩ := Triples.triple_tradeoff hk hk' hc' hd hr
  exact ⟨q,hq,he.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hsize 2)) _)⟩

/-- Simultaneous feasibility at the limiting coefficient. -/
theorem elimination_exact_boundary (N : ℕ) :
    ∃ m M d, N ≤ m ∧ 48 ≤ m ∧ EliminationEstimates m M d ∧ 4232*M = 8470*(m*m) := by
  let u := N+48
  let m := 4232*u
  let z := m*u
  have hm : N+48 ≤ m := by unfold m u; omega
  have hz : m ≤ z := by
    have h := Nat.mul_le_mul_left m (show 1 ≤ u by unfold u; omega)
    simpa [z] using h
  have hn : m*m = 4232*z := by unfold z m; ring
  have ha : m*(m-1)+m = m*m := by
    nth_rw 3 [← Nat.mul_one m]
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
  clear_value z m
  refine ⟨m,8470*z,360*z,by omega,by omega,⟨by omega,by omega,?_⟩,by omega⟩
  intro k _ _
  refine ⟨6*z,by omega,?_⟩
  rw [hn]
  apply le_add_right
  linarith only [Nat.zero_le z,Nat.zero_le k]

/-- No larger eventual coefficient follows from these estimates alone,
even with arbitrary recombination across parameter values. -/
theorem elimination_coefficient_limit {a b N : ℕ}
    (h : ∀ m M d, N ≤ m → 48 ≤ m → EliminationEstimates m M d → a*(m*m) ≤ b*M) :
    4232*a ≤ 8470*b := by
  obtain ⟨m,M,d,hm,hm',he,hr⟩ := elimination_exact_boundary N
  apply le_of_mul_le_mul_left _ (show 0 < m*m from Nat.mul_pos (by omega) (by omega))
  have h₁ := Nat.mul_le_mul_left 4232 (h m M d hm hm' he)
  have h₂ := congrArg (fun x => b*x) hr
  linarith only [h₁,h₂]

end QGCT.Quantum
