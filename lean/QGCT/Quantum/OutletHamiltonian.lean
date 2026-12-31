module

public import QGCT.Quantum.OutletTerminal

/-!
# Directed Hamiltonicity and controlled exits after repeated assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual

namespace QGCT.Quantum.Outlet

open QGCT.BooleanSemantics (directedHamiltonian)

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

def cutoff (k : ℕ) :=
  let K := Frame.canopyBound k 2
  12*(k*K*K)+30 + Frame.initialBound (k*K) K K +
    Frame.Fence.allowance K (k*K) (Frame.span (k*K) k) + 1 + 36946*k

theorem all_circuits (hk : 1 ≤ k) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    61*k*(m*m) ≤ (19*k+262301)*C.size+2820*(m*m) := by
  let K := Frame.canopyBound k 2
  change 12*(k*K*K)+30 + Frame.initialBound (k*K) K K +
    Frame.Fence.allowance K (k*K) (Frame.span (k*K) k) + 1 + 36946*k ≤ m at hm
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨F,p,X,Y,hs,hle,hu⟩ := Frame.canopyStart (arcInputs m) ho k (by decide : 2 ≤ 4)
  have ht := Frame.outletTerminal hs hc hle hk (show 12*(k*K*K)+30 ≤ m by omega)
    (show Frame.initialBound (k*K) K K ≤ m by omega)
    (show Frame.Fence.allowance K (k*K) (Frame.span (k*K) k) < m by omega) hu
  have h₁ := hs.price
  change 4*F.mass.card+13*(arcInputs m).card ≤
    4*(Frame.start (arcInputs m) o ho).mass.card+13*F.active.card at h₁
  have h₂ := card_le_card F.sub
  have h₃ := (card_le_card (Frame.mass_live (Frame.start (arcInputs m) o ho))).trans
    (Frame.live_le _)
  rw [card_arcInputs] at h₁ h₂
  have he : m*(m-1)+m=m*m := by
    rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h₄ : 36946*k ≤ m*m := by
    have := Nat.mul_le_mul_left m (show 1 ≤ m by omega)
    omega
  linarith only [ht,Nat.mul_le_mul_left k h₁,Nat.mul_le_mul_left k h₂,
    Nat.mul_le_mul_left k h₃,congrArg (k*·) he,
    Nat.mul_le_mul_left m (show k≤m by omega),h₄]

theorem minimum (hk : 1 ≤ k) (hm : cutoff k ≤ m) :
    61*k*(m*m) ≤ (19*k+262301)*
      complexity interpretation (single (directedHamiltonian m))+2820*(m*m) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

theorem explicit (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*5+1)*(m*m) ≤
      5*complexity interpretation (single (directedHamiltonian m)) := by
  have := minimum (by omega) hm
  subst k
  omega
end QGCT.Quantum.Outlet
