module

public import QGCT.Quantum.PulseGrid

/-!
# A fixed ensemble of selectors independent of the circuit
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m A r h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical

variable {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : Modes m → (Labels m → Bool) → Advice}
    {z : Modes m → (Labels m → Bool) → Fin C.size → Symbol}

private lemma average_aux {J : Type} [Fintype J] {S : Finset J}
    {b : ℕ} {v : J → ℕ} (hs : Fintype.card J ≤ 2*S.card) (h : ∀ j ∈ S, b ≤ 88*v j) :
    Fintype.card J*b ≤ 176*∑ j, v j := by
  have he := sum_le_sum h
  rw [sum_const,smul_eq_mul,← mul_sum] at he
  have hu := sum_le_sum_of_subset (f:=v) (subset_univ S)
  linarith only [he,hu,Nat.mul_le_mul_right b hs]

/-- The ensemble is specified by the input length and base labeling before the
circuit is known. The dictionary and local recodings may depend on the mode. -/
theorem average (G : Grid m) (hm : 32 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hA : 0 < A) (hg : C.size ≤ A*(m*m)) (hr : 7744*(A*4^r) ≤ m*m)
    (hd : ∀ u, Describes ((play G hm u).signals C) (θ u) (z u))
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*colors A r*h ≤ m*m) :
    Fintype.card (Modes m)*(r*(m*m*volume (Labels m))) ≤ 176*∑ u, ∑ g, influence (z u) g := by
  obtain ⟨U,hU,hu⟩ := majority_ready G hm hA hg hr
  exact average_aux hU fun u h => (hu u h).stable hc (hd u) he hh

/-- The unrecoded version has no advice loss. -/
theorem average_actual (G : Grid m) (hm : 32 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hA : 0 < A) (hg : C.size ≤ A*(m*m)) (hr : 7744*(A*4^r) ≤ m*m) :
    Fintype.card (Modes m)*(r*(m*m*volume (Labels m))) ≤
      88*∑ u, ∑ g, influence ((play G hm u).signals C) g := by
  obtain ⟨U,hU,hu⟩ := majority_ready G hm hA hg hr
  have he := sum_le_sum (s:=U) fun u h => (hu u h).actual hc
  rw [sum_const,smul_eq_mul,← mul_sum] at he
  have hs := sum_le_sum_of_subset
    (f:=fun u => ∑ g, influence ((play G hm u).signals C) g) (subset_univ U)
  linarith only [he,hs,Nat.mul_le_mul_right (r*(m*m*volume (Labels m))) hU]

end QGCT.Quantum.Pulse
