module

public import QGCT.Quantum.SurplusSingle

/-!
# A strict gain over three gates per input bit

The structural estimate controls the number of ordinary inputs.
Three separate charges control the remaining inputs. Each estimate
is uniform in the wiring of the shared circuit.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

open QGCT.BooleanSemantics QGCT.Quantum.Shield

variable {m k : ℕ} {C : Circuit signature (m*m) 1}

private lemma arithmetic {M N G U S P : ℕ} (hm : k ≤ m) (hk : k = 1000000000000)
    (hm' : k*m ≤ M) (he : N+m=M)
    (h₀ : 10*N ≤ 3*G+10*S+300*(U+1)+2120*P)
    (h₁ : 12*S ≤ M+12*U)
    (h₂ : 3*k*N+k*U ≤ (k+257)*G+196*N)
    (h₃ : 17*(3*k*N)+k*P ≤ 17*((k+257)*(G+2)+196*N)) :
    (3*221184+1)*M ≤ 221184*G := by
  subst k
  linarith only [hm,hm',he,h₀,h₁,h₂,h₃]

theorem Rigid.size {A : Finset (Gain C (arcInputs m))} (f : Rigid A)
    (hk : k = 1000000000000) (hm : k ≤ m) (ho : Bridge.minimumOrder 12 ≤ m)
    (ht : threshold k ≤ m) (hv : 201*(12*cost k+37) ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*221184+1)*(m*m) ≤ 221184*C.size := by
  rcases single_bound (by omega) ho hc with hs | hs
  · have hu := Bridge.nonbinary (k:=k) (by omega) (by omega) ht hc
    have hp := f.toPack.charge (by omega) ht hv hc
    have he : m*(m-1)+m=m*m := by
      rw [← show m*(m-1+1)=m*m by rw [Nat.sub_add_cancel (by omega)],Nat.mul_add,Nat.mul_one]
    exact arithmetic hm hk (Nat.mul_le_mul_right m hm) he f.count hs hu hp
  exact hs

def cutoff (k : ℕ) : ℕ :=
  k + Bridge.minimumOrder 12 + threshold k + 201*(12*cost k+37)

theorem all_circuits (hk : k = 1000000000000) (hm : cutoff k ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    (3*221184+1)*(m*m) ≤ 221184*C.size := by
  obtain ⟨G,he,hg,hn⟩ := normal_exists C hc
  obtain ⟨A,ha⟩ := full_exists G (arcInputs m)
  unfold cutoff at hm
  have f : Rigid A := ⟨⟨ha,hn⟩,asymmetric_hc (by omega) hg⟩
  rw [← he]
  have hv := (Nat.le_add_left _ _).trans hm
  have h₁ := (Nat.le_add_right _ _).trans hm
  have ht := (Nat.le_add_left _ _).trans h₁
  have h₂ := (Nat.le_add_right _ _).trans h₁
  exact f.size hk ((Nat.le_add_right _ _).trans h₂) ((Nat.le_add_left _ _).trans h₂) ht hv hg

theorem minimum (hk : k = 1000000000000) (hm : cutoff k ≤ m) :
    (3*221184+1)*(m*m) ≤
      221184*complexity interpretation (single (directedHamiltonian m)) := by
  obtain ⟨C,hc,hs⟩ := exists_computes_size_eq_complexity
    (I:=interpretation) (f:=single (directedHamiltonian m))
  rw [← hs]
  exact all_circuits hk hm hc

end QGCT.Quantum.Surplus
