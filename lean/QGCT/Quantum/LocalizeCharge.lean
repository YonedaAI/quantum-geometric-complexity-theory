module

public import QGCT.Quantum.LocalizeChart

/-!
# Charging the entire packing without loss from vertex sampling

The expansion by a factor twelve affects the error term only.
The useful binary gate budget is measured in the original circuit.
There is no restriction on the number or location of pinned vertices.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Localize

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k b : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))}

theorem conserve (D : Chart C (arcInputs m)) (hb : D.Bound b) (hk : 0 < k)
    (hm : 12*amount k (radius k b)+24 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*D.active.card ≤ k*D.binary.card+257*C.size+195*(m*(m-1))+
      27*k+k*penalty k (radius k b) m := by
  obtain ⟨F,he,hb',hr⟩ := D.conserve_until hb k
  have hf : Resilient (directedHamiltonian m) (arcInputs m) (amount k (radius k b)) :=
    hamiltonian_resilient (by omega)
  obtain ⟨R⟩ := F.masks (k:=k) hb' hc (hf.mono (by unfold amount;omega))
  obtain ⟨Z⟩ := R.anchor hk
  obtain ⟨K⟩ := Z.cut hk
  have ht := K.all_kept hb' hc hf
  have h₁ := K.label_cost ht (η:=penalty k (radius k b) m)
    (readout_bound (K.readout ht hc) ((F.labels_sub k).trans F.sub) hm
      (fun _ hi => (K.assignment_card hb' hi).trans (by unfold amount;omega))
      (fun i _ => K.ties_card ht i))
  have h₂ : F.live.card ≤ F.binary.card+F.remainder := by
    have := F.thin_card
    unfold Chart.remainder
    omega
  have h₃ : D.population ≤ C.size+(arcInputs m).card :=
    Nat.add_le_add D.live_le (card_le_card D.sub)
  rw [card_arcInputs] at h₃
  linarith only [h₁,h₃,Nat.mul_le_mul_left k h₂,Nat.mul_le_mul_left k he,
    Nat.mul_le_mul_left k (F.labels_card k),F.cost_bound k,hr]

theorem charge (h : Pack A) (hk : 0 < k)
    (hm : 12*amount k (radius k 6)+24 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*A.card ≤ (k+3084)*C.size+195*(m*(m-1))+
      27*k+k*penalty k (radius k 6) m := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (arcInputs m).card by omega)
  obtain ⟨M⟩ := assignment h a
  obtain ⟨D,hb,he⟩ := M.chart h o ho
  have hp := conserve D hb hk hm (M.computes hc)
  rw [card_arcInputs] at he
  conv at hp => rhs;lhs;lhs;lhs;rhs;rhs;change C.size*12
  linarith only [hp,Nat.mul_le_mul_left k he]

def margin (k : ℕ) := 27*k+k*penalty k (radius k 6) 1

theorem full_charge (h : Pack A) (hk : 0 < k)
    (hm : 12*amount k (radius k 6)+24 ≤ m) (hm' : margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*A.card ≤ (k+3084)*C.size+196*(m*(m-1)) := by
  have hp := charge h hk hm hc
  have h₀ := Nat.mul_le_mul_left m hm'
  have h₁ := Nat.mul_le_mul_left (27*k+k*3^(k*k)) (show 1 ≤ m by omega)
  unfold margin penalty at h₀
  unfold penalty at hp
  linarith only [hp,h₀,h₁]

end QGCT.Quantum.Localize
