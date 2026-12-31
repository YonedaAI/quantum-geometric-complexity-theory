module

public import QGCT.Quantum.ResidualSlots

/-!
# Balancing the terminal slot estimate with the unique-reader charge
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

open QGCT.BooleanSemantics (directedHamiltonian)

namespace Frame

variable {m k l K P : ℕ} {C : Circuit signature (m*m) 1}
    {D F : Frame C (arcInputs m) (fun _ => True)}
    {X : Finset (Fin (m*m))} {Y : Finset (Fin C.size)}

theorem Stage.regular (a : D.Stage F P X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hm : 12*(l*P)+30 ≤ m) : F.Regular l P X Y := by
  refine ⟨⟨a.standard,a.aligned,a.bound,a.maximal.full⟩,Or.inl a.maximal,swaps F a.bound hc hm,?_⟩
  intro i hi Q hn hs z
  obtain ⟨x,y,hx,hv,he⟩ := hamiltonian_resilient (by omega) _ (F.sub (active_selected hi))
    Q hn hs z
  exact ⟨x,y,trivial,trivial,hx,fun _ h => hv _ (by simpa using h),F.out_change hc he⟩

private lemma cancel {K k j A B C G : ℕ} (hK : 1 ≤ K)
    (h : 3*(k*K)*A + k*K*j ≤ k*K*B + (229+28*K)*C + 197*G) :
    3*k*A + k*j ≤ k*B + 257*C + 197*G := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK,Nat.mul_le_mul_left G hK]

private lemma cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*B ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK,Nat.zero_le (k*K*A)]

theorem terminal (a : D.Stage F P X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hK : P ≤ K) (hk : 0 < k)
    (hm : 12*(k*K*K)+30 ≤ m) (ht : initialBound (k*K) K K ≤ m)
    (hu : k*F.pressure X Y ≤ 14*C.size+k) :
    37*k*F.active.card ≤ 12*k*F.mass.card + 138475*C.size + 1773*(m*m) + 19443*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : F.Bound K := fun g => (a.bound g).trans hK
  have hx : F.bounded K := fun g => (a.bounded g).trans hK
  have hr : F.Regular (k*K) P X Y := a.regular hc (by
    have := Nat.mul_le_mul_left (k*K) hK
    omega)
  have h₃ := F.surcharge hb hx a.aligned (Nat.mul_pos hk h₂) h₁ ht hc
  have h₄ := cancel h₂ h₃
  have h₅ := cost h₂ (F.cost_bound (k*K) hx h₂)
  have h₆ : F.waste.card ≤ F.pressure X Y := by unfold pressure;omega
  linarith only [h₄,h₅,hu,Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k F.waste_card.le,
    Nat.mul_le_mul_left k F.waste_card.ge,Nat.mul_le_mul_left k hr.single_rate,
    Nat.mul_le_mul_left k hr.structural,Nat.mul_le_mul_left k (F.selected_count (k*K) X Y)]

end Frame

end QGCT.Quantum.Residual
