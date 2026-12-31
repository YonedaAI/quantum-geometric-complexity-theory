module

public import QGCT.Quantum.CanopySlots

/-!
# Balancing one-reader surcharges against tree occupancy
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics (directedHamiltonian)

namespace Frame

variable {ρ m k l K P : ℕ} {C : Circuit signature (m*m) 1}
    {D F : Frame C (arcInputs m) (fun _ => True)}
    {X : Finset (Fin (m*m))} {Y : Finset (Fin C.size)}

theorem Halt.dense (a : D.Halt F P ρ X Y) (hρ : 2 ≤ ρ) (h₆ : ρ ≤ 6)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 12*(l*P)+30 ≤ m) : F.Dense l P X Y ρ := by
  have hr : F.Stage F P X Y :=
    ⟨a.standard,a.aligned,a.bound,a.bounded,a.positive,le_rfl,a.maximal.sealed (by omega) hρ⟩
  exact ⟨hr.regular hc hm,by omega,a.maximal.sealed le_rfl hρ,
    fun _ ha hx ht b => a.maximal.cap ha hx (ht.trans h₆) ht b⟩

private lemma canopy_cancel {K k j A B C G : ℕ} (hK : 1 ≤ K)
    (h : 3*(k*K)*A + k*K*j ≤ k*K*B + (229+28*K)*C + 197*G) :
    3*k*A + k*j ≤ k*B + 257*C + 197*G := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK,Nat.mul_le_mul_left G hK]

private lemma canopy_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*B ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK,Nat.zero_le (k*K*A)]

theorem canopyTerminal (a : D.Halt F P 6 X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hK : P ≤ K) (hk : 0 < k)
    (hm : 12*(k*K*K)+30 ≤ m) (ht : initialBound (k*K) K K ≤ m)
    (hu : k*F.pressure X Y ≤ 14*C.size+k) :
    101*k*F.active.card ≤ 32*k*F.mass.card + 360435*C.size + 4925*(m*m) + 50551*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : F.Bound K := fun g => (a.bound g).trans hK
  have hx : F.bounded K := fun g => (a.bounded g).trans hK
  have hr : F.Dense (k*K) P X Y 6 := a.dense (by decide) (by decide) hc (by
    have := Nat.mul_le_mul_left (k*K) hK
    omega)
  have h₃ := F.surcharge hb hx a.aligned (Nat.mul_pos hk h₂) h₁ ht hc
  have h₄ := canopy_cancel h₂ h₃
  have h₅ := canopy_cost h₂ (F.cost_bound (k*K) hx h₂)
  have h₆ : F.waste.card ≤ F.pressure X Y := by unfold pressure;omega
  linarith only [h₄,h₅,hu,Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k F.waste_card.le,
    Nat.mul_le_mul_left k F.waste_card.ge,Nat.mul_le_mul_left k hr.single_rate,
    Nat.mul_le_mul_left k hr.structural,Nat.mul_le_mul_left k (F.selected_count (k*K) X Y)]

end Frame

end QGCT.Quantum.Residual
