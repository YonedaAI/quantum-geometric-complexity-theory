module

public import QGCT.Quantum.GuardLabels

/-!
# Combining local elimination and the terminal mask count

The coefficient three appears twice. Each eliminated input pays
three binary gates. Each remaining isolated mask consumes one
distinct readout up to the collision error, giving a second
three-gate charge on the terminal live set.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components QGCT.Quantum.Scope

namespace QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut

variable {n k P : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {D : Chart C A} {R : D.Masks k} {Z : R.Anchor} (K : Z.Cut)

variable {g h t : Fin C.size}

open Classical

variable {η : ℕ}

theorem label_cost (hm : R.marked ⊆ Z.retained)
    (hl : (D.labels k).card ≤ ((D.labels k).image K.owner).card + η) :
    3*k*(D.labels k).card ≤ k*D.live.card + 14*C.size + 2*k + k*η := by
  have h₁ : ((D.labels k).image K.owner).card ≤ K.roots.card :=
    card_le_card (image_subset_iff.mpr fun _ hi => K.label_owner hm hi)
  have h₂ : 3*(D.labels k).card ≤ D.live.card + 2*Z.points.card + K.extra.card + η := by
    have := K.root_card
    have := Z.volume hm
    omega
  linarith only [Nat.mul_le_mul_left k h₂,Z.cost,K.cost]

theorem budget (hp : D.paid) (hr : k*D.remainder ≤ 15*(C.size+A.card) + k)
    (hm : R.marked ⊆ Z.retained)
    (hl : (D.labels k).card ≤ ((D.labels k).image K.owner).card + η) :
    3*k*A.card ≤ (k+257)*C.size + 195*A.card + 27*k + k*η := by
  have h₁ := K.label_cost hm hl
  have h₂ : D.live.card ≤ D.binary.card + D.remainder := by
    have := D.thin_card
    unfold Chart.remainder
    omega
  unfold Chart.paid at hp
  linarith only [h₁,Nat.mul_le_mul_left k h₂,Nat.mul_le_mul_left k hp,
    Nat.mul_le_mul_left k (D.labels_card k),D.cost_bound k,hr]

open QGCT.BooleanSemantics (directedHamiltonian)

def penalty (k P m : ℕ) := 8*(4*(amount k P+1)*m)+3^(k*k)

theorem hamiltonian {m : ℕ} {G : Circuit signature (m*m) 1}
    {L : Chart G (arcInputs m)} {B : L.Masks k} {Y : B.Anchor} (X : Y.Cut)
    (hm : 12*amount k P+24 ≤ m) (hc : G.Computes interpretation (single (directedHamiltonian m)))
    (hp : L.paid) (hb : L.Bound P) (hr : k*L.remainder ≤ 15*(G.size+(arcInputs m).card) + k) :
    3*k*(arcInputs m).card ≤ (k+257)*G.size + 195*(arcInputs m).card + 27*k +
      k*penalty k P m := by
  have h := X.all_kept hb hc (hamiltonian_resilient (by omega))
  refine X.budget hp hr h ?_
  have hsub : L.labels k ⊆ arcInputs m := (L.labels_sub k).trans L.sub
  exact readout_bound (X.readout h hc) hsub hm
    (fun i hi => (X.assignment_card hb hi).trans (by unfold amount;omega))
    (fun i _ => X.ties_card h i)

end QGCT.Quantum.Guard.Chart.Masks.Anchor.Cut
