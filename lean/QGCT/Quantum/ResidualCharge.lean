module

public import QGCT.Quantum.ResidualPanels
public import QGCT.Quantum.ResidualDiscard
public import QGCT.Quantum.ResidualLabels

/-!
# A three-gate lower bound on an arbitrary exposed residual graph

The first error term is proportional to the number of original
gates times the maximum exposed support of an inactive gate. For a
fixed number of dead-gate removals it can be made arbitrarily small
after division by k. Pins need not describe a single globally useful
restriction, and only inputs on the promise are tested.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics

namespace Frame

open Masks.Anchor.Cut

variable {m k K P : ℕ} {C : Circuit signature (m*m) 1} {E : Finset (Fin (m*m))}
    {π : BitString (m*m) → Prop}
    (D : Frame C E π) {f : BooleanFunction (m*m)}

def depth (K P k : ℕ) := amount k (radius K k P)

def margin (K P k : ℕ) := 27*k+k*(8*(depth K P k+4)+3^(k*k))

theorem conservation (hK : D.bounded K) (hb : D.Bound P)
    (hk : 0 < k) (het : 1 ≤ K) (hc : C.Computes interpretation (single f))
    (hp : Panel π f E (depth K P k)) (he : depth K P k+8*m+1 < E.card) :
    3*k*D.active.card ≤ k*D.binary.card + (229+28*K)*C.size +
      195*E.card + 27*k + k*(8*(depth K P k+4*m)+3^(k*k)) := by
  obtain ⟨F,paid,hu,hb',hr⟩ := D.stop hK hb k
  have hf := hp.resilient he
  obtain ⟨R⟩ := F.masks (k:=k) hb' hc (hf.mono (by unfold depth amount;omega))
  obtain ⟨Z⟩ := R.anchor hk
  obtain ⟨T⟩ := Z.cut hk
  have ht := T.all_kept hb' hc hf
  have h₁ := T.label_cost ht (η:=8*(depth K P k+4*m)+3^(k*k))
    (hp.readout (T.readout ht hc) ((F.labels_sub k).trans F.sub)
      (fun _ hi => (T.assignment_card hb' hi).trans (by unfold depth amount;omega))
      (fun i _ => T.ties_card ht i))
  have h₂ : F.live.card ≤ F.binary.card + F.remainder := by
    have := F.thin_card
    unfold remainder
    omega
  have h₃ : D.population ≤ C.size+E.card :=
    Nat.add_le_add D.live_le (card_le_card D.sub)
  linarith only [h₁,h₃,Nat.mul_le_mul_left k h₂,Nat.mul_le_mul_left k paid,
    Nat.mul_le_mul_left k (F.labels_card k),F.cost_bound k hu het,hr,
    Nat.zero_le (k*(F.costly k).card)]

theorem charge (hK : D.bounded K) (hb : D.Bound P)
    (hk : 0 < k) (het : 1 ≤ K) (hc : C.Computes interpretation (single f))
    (hp : Panel π f E (depth K P k)) (he : depth K P k+8*m+1 < E.card)
    (hm : margin K P k ≤ m) :
    3*k*D.active.card ≤ k*D.binary.card + (229+28*K)*C.size + 196*(m*m) := by
  have ha : E.card ≤ m*m := by simpa using card_le_univ E
  have h₁ := D.conservation hK hb hk het hc hp he
  have h₂ := Nat.mul_le_mul_left m hm
  have h₃ := Nat.mul_le_mul_left (27*k+k*(8*depth K P k+3^(k*k))) (show 1 ≤ m by
    by_contra! h
    have : m = 0 := by omega
    have hz : m*m=0 := by rw [this]
    omega)
  unfold margin at h₂
  linarith only [ha,h₁,h₂,h₃]

end Frame

end QGCT.Quantum.Residual
