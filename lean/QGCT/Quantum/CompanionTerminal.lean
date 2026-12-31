module

public import QGCT.Quantum.CompanionCount

/-!
# Balancing the residual gate charges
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

private lemma companion_cancel {K k j A B C G : ℕ} (hK : 1 ≤ K)
    (h : 3*(k*K)*A + k*K*j ≤ k*K*B + (229+28*K)*C + 199*G) :
    3*k*A + k*j ≤ k*B + 257*C + 199*G := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK,Nat.mul_le_mul_left G hK]

private lemma companion_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*(A+B) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK]

theorem companionTerminal (a : D.Halt F P 3 X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hK : P ≤ K) (hk : 0 < k)
    (hm : 12*(k*K*K)+30 ≤ m) (ht : initialBound (k*K) K K ≤ m)
    (hw : Fence.allowance K (k*K) (span (k*K) k) < m)
    (hu : k*F.pressure X Y ≤ 14*C.size+k) :
    36*k*F.active.card + 3*k*(F.side (k*K)).card ≤
      11*k*F.mass.card + 206039*C.size + 1393*(m*m) + 29168*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : F.Bound K := fun g => (a.bound g).trans hK
  have hx : F.bounded K := fun g => (a.bounded g).trans hK
  have hr : F.Dense (k*K) P X Y 3 := a.dense (by decide) (by decide) hc (by
    have := Nat.mul_le_mul_left (k*K) hK
    omega)
  have h₃ := hr.surcharge_parents hb hx a.aligned (Nat.mul_pos hk h₂) h₁ ht hc
  have h₄ := companion_cancel h₂ h₃
  change 3*k*F.active.card+k*((F.solo (k*K)).card+(F.side (k*K)).card) ≤ _ at h₄
  have h₅ := companion_cost h₂ (F.cost_bound (k*K) hx h₂)
  have h₆ : F.waste.card ≤ F.pressure X Y := by unfold pressure;omega
  obtain ⟨τ,hτ,hcut⟩ := F.pick_rim (k*K) X Y hk
  have hE : F.Escapes (k*K) P X Y τ := by
    refine ⟨hr.toRegular,?_⟩
    intro i U he
    by_contra! hn
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) hτ.le
    apply hw.not_ge
    exact he.size hr.toRegular hb hc (hn.trans (by unfold span;omega))
  have hw' : ∀ i U, F.Box (k*K) X Y i U → (k*K+1)^(τ+1) < U.card := by
    intro i U he
    by_contra! hn
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) (show τ+1 ≤ k by omega)
    apply hw.not_ge
    exact he.size hr.toRegular hb hc (hn.trans (by unfold span;omega))
  have hf : F.flexible (k*K) P X Y := by
    intro i hi Q hn hs z
    have := Nat.mul_le_mul_left (k*K) hK
    have := Nat.mul_le_mul_right K (show 1 ≤ k*K from Nat.mul_pos hk h₂)
    obtain ⟨x,y,hx,hv,he⟩ := hamiltonian_resilient (by omega) _ (F.sub (active_selected hi))
      Q hn hs z
    exact ⟨x,y,hx,fun _ h => hv _ (by simpa using h),F.out_change hc he⟩
  linarith only [h₄,h₅,hu,hcut,Nat.zero_le (k*(F.heavy (k*K)).card),Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k F.waste_card.le,
    Nat.mul_le_mul_left k F.waste_card.ge,Nat.mul_le_mul_left k hr.single_rate,
    Nat.mul_le_mul_left k (hE.structural_three hf hw' hr),Nat.mul_le_mul_left k (F.selected_count (k*K) X Y)]

end Frame
end QGCT.Quantum.Residual
