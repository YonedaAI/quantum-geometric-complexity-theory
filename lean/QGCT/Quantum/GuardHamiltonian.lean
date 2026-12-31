module

public import QGCT.Quantum.GuardEstimate

/-!
# Gate elimination with local assignments for directed Hamiltonicity

The parameter k counts rounds. A circuit computes the given Boolean
function on all m² arc bits, including loops, in the ordinary shared
De Morgan basis with arbitrary fanout and no restriction on depth.
-/

@[expose] public section

noncomputable section

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)

namespace QGCT.Quantum

open Guard.Chart Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

theorem hamiltonian_guard_tradeoff (hk : 0 < k)
    (hm : 12*amount k (radius k 0)+24 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1)) ≤ (k+257)*C.size + 195*(m*(m-1)) +
      27*k + k*penalty k (radius k 0) m := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨D,hp,hb,hr⟩ := stopping o ho (arcInputs m) k
  have hf : Resilient (directedHamiltonian m) (arcInputs m) (amount k (radius k 0)) :=
    hamiltonian_resilient (by omega)
  obtain ⟨R⟩ := D.masks (k:=k) hb hc (hf.mono (by unfold amount;omega))
  obtain ⟨Z⟩ := R.anchor hk
  obtain ⟨K⟩ := Z.cut hk
  simpa only [card_arcInputs] using K.hamiltonian hm hc hp hb hr

theorem hamiltonian_guard_complexity (hk : 0 < k)
    (hm : 12*amount k (radius k 0)+24 ≤ m) :
    3*k*(m*(m-1)) ≤ (k+257)*complexity interpretation (single (directedHamiltonian m)) +
      195*(m*(m-1)) + 27*k + k*penalty k (radius k 0) m := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (directedHamiltonian m))
  rw [← hs]
  exact hamiltonian_guard_tradeoff hk hm hc

def guardError (k : ℕ) := 30*k + k*penalty k (radius k 0) 1

theorem hamiltonian_guard_finite (hk : 0 < k)
    (hm : 12*amount k (radius k 0)+24 ≤ m) :
    3*k*(m*m) ≤ (k+257)*complexity interpretation (single (directedHamiltonian m)) +
      195*(m*m) + guardError k*m := by
  have he : m*(m-1)+m = m*m := by
    rw [← show m*(m-1+1) = m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
  have h := hamiltonian_guard_complexity hk hm
  have hm' : 1 ≤ m := by omega
  unfold guardError
  unfold penalty at h ⊢
  linarith only [h,congrArg (fun a => k*a) he,he,hm',
    Nat.mul_le_mul_left (27*k+k*3^(k*k)) hm']

end QGCT.Quantum
