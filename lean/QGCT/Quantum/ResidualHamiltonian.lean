module

public import QGCT.Quantum.ResidualTerminal

/-!
# Residual gate prices for unrestricted directed Hamiltonicity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics (directedHamiltonian)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

def cutoff (k : ℕ) :=
  let K := Frame.finalBound k 2
  12*(k*K*K)+30 + Frame.initialBound (k*K) K K + 19443*k

theorem all_circuits (hk : 1 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    37*k*(m*m) ≤ (12*k+138475)*C.size+1811*(m*m) := by
  let K := Frame.finalBound k 2
  change 12*(k*K*K)+30 + Frame.initialBound (k*K) K K + 19443*k ≤ m at hm
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨F,p,X,Y,hs,hle,hu⟩ := Frame.from_start (arcInputs m) ho k
  have ht := Frame.terminal hs hc hle hk (show 12*(k*K*K)+30 ≤ m by omega)
    (show Frame.initialBound (k*K) K K ≤ m by omega) hu
  have h₁ := hs.price
  change 2*F.mass.card+7*(arcInputs m).card ≤
    2*(Frame.start (arcInputs m) o ho).mass.card+7*F.active.card at h₁
  have h₂ := card_le_card F.sub
  have h₃ := (card_le_card (Frame.mass_live (Frame.start (arcInputs m) o ho))).trans
    (Frame.live_le _)
  rw [card_arcInputs] at h₁ h₂
  have he : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₄ : 19443*k ≤ m*m := by
    have := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    omega
  linarith only [ht,Nat.mul_le_mul_left k h₁,Nat.mul_le_mul_left k h₂,
    Nat.mul_le_mul_left k h₃,congrArg (k*·) he,
    Nat.mul_le_mul_left m (show k≤m by omega),h₄]

theorem minimum (hk : 1 ≤ k) (hm : cutoff k ≤ m) :
    37*k*(m*m) ≤ (12*k+138475)*
      complexity interpretation (single (directedHamiltonian m))+1811*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc



theorem explicit (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*13+1)*(m*m) ≤
      13*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega



end QGCT.Quantum.Residual
