module

public import QGCT.Quantum.PromisedChart

/-!
# What the compiler charges

The charged sites are precisely bounded by the binary gates in H.
The factor eighteen from implementing the promise affects only the
lower order term. All inputs outside T remain in the count.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Promised

open QGCT.BooleanSemantics QGCT.Quantum.Scope QGCT.Quantum.Guard
open QGCT.Quantum.Guard.Chart QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {m k : ℕ} {C : Circuit signature (m*m) 1} {P : BitString (m*m) → Prop}
  {z : BitString (m*m)} {T : Finset (Fin (m*m))} {H : Finset (Fin C.size)}

def depth (k : ℕ) := amount k (radius k 6)

def Rich (P : BitString (m*m) → Prop) (d : ℕ) :=
  ∀ f : BooleanFunction (m*m), (∀ x, P x → f x = directedHamiltonian m x) →
    Shield.Panels f (arcInputs m) d

theorem conserve {f : BooleanFunction (m*m)} (D : Chart C (arcInputs m))
    (hb : D.Bound 6) (hk : 0 < k) (hm : 12*depth k+30 ≤ m)
    (hm' : Localize.margin k ≤ m-1) (hc : C.Computes interpretation (single f))
    (hp : Shield.Panels f (arcInputs m) (depth k)) :
    3*k*D.active.card ≤ k*D.binary.card+257*C.size+196*(m*(m-1)) := by
  have hE : depth k+8*m+1 < (arcInputs m).card := by
    simpa [Shield.free] using Shield.free_large (m:=m) (k:=depth k) ∅ (by simpa [vertices])
  obtain ⟨F,he,hb',hr⟩ := D.conserve_until hb k
  have hf := hp.resilient hE
  obtain ⟨R⟩ := F.masks (k:=k) hb' hc (hf.mono (by unfold depth amount;omega))
  obtain ⟨Z⟩ := R.anchor hk
  obtain ⟨K⟩ := Z.cut hk
  have ht := K.all_kept hb' hc hf
  have h₁ := K.label_cost ht (η:=8*(depth k+4*m)+3^(k*k))
    (hp.readout (K.readout ht hc) ((F.labels_sub k).trans F.sub)
      (fun _ hi => (K.assignment_card hb' hi).trans (by unfold depth amount;omega))
      (fun i _ => K.ties_card ht i))
  have h₂ : F.live.card ≤ F.binary.card+F.remainder := by
    have := F.thin_card
    unfold Chart.remainder
    omega
  have h₃ : D.population ≤ C.size+(arcInputs m).card :=
    Nat.add_le_add D.live_le (card_le_card D.sub)
  rw [card_arcInputs] at h₃
  have h₄ := Nat.mul_le_mul_left m hm'
  have h₅ := Nat.mul_le_mul_left (27*k+k*(8*depth k+3^(k*k))) (show 1 ≤ m by omega)
  unfold Localize.margin penalty at h₄
  unfold depth at h₁ h₅
  linarith only [h₁,h₃,h₄,h₅,Nat.mul_le_mul_left k h₂,Nat.mul_le_mul_left k he,
    Nat.mul_le_mul_left k (F.labels_card k),F.cost_bound k,hr,
    Nat.zero_le (k*m*amount k (radius k 6))]

open Classical in
theorem charge (hk : 0 < k) (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hp : Rich P (depth k)) (h : ∀ g ∉ H, Resolved C P z T g) :
    3*k*(arcInputs m \ T).card ≤ k*(H.filter (Binary C)).card+4626*C.size+196*(m*(m-1)) := by
  have hA : 1 < (arcInputs m).card := by
    rw [card_arcInputs]
    exact lt_of_lt_of_le (by decide : 1 < 4*3) (Nat.mul_le_mul (by omega) (by omega))
  obtain ⟨o,ho⟩ := Unbranched.output_gate hc (hamiltonian_resilient (by omega)) hA
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (arcInputs m).card by omega)
  obtain ⟨D,hD⟩ := plan a h
  obtain ⟨L,hb,ha,hg⟩ := D.chart o ho (arcInputs m)
  have ht := conserve L hb hk hm hm' D.computes (hp _ (D.agrees hD hc))
  rw [ha] at ht
  have he : D.circuit.size = C.size*18 := rfl
  linarith only [ht,he,Nat.mul_le_mul_left k hg]

end QGCT.Quantum.Promised
