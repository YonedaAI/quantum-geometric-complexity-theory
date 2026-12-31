module

public import QGCT.Quantum.SpireSupply

/-!
# The terminal inequality after all local exclusions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Tower

variable {m k K P d : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {S T X : Finset (Fin (m*m))} {g h : Fin C.size}
    {B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}
    {Y U V : Finset (Fin C.size)}

open scoped Classical

variable {A : Finset (Fin (m*m))} {D G : Frame C A π}

private lemma spire_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*(A+B) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK]

theorem Stop.spire (a : D.Stop G P X Y)
    {X' : Finset (Fin (m*m))} {Y' : Finset (Fin C.size)} {r s : ℕ}
    (b : G.Supply (k*K) P X Y X' Y' r s)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B (request k K)) (ha : D.active ⊆ eligible B)
    (hK : P ≤ K) (hk : 0 < k)
    (hu : k*G.pressure X Y ≤ 14*C.size+k) :
    15*k*G.active.card ≤ 4*k*G.mass.card + 240000*k*Supply.defect G (k*K) X' Y' r s +
      300000*C.size + 32000*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : G.Bound K := fun g => (a.bound g).trans hK
  have hx : G.bounded K := fun g => (a.bounded g).trans hK
  have he := Nat.mul_le_mul_left k b.pressure
  have hr := b.strong
  have h₅ := spire_cost h₂ (G.cost_bound (k*K) hx h₂)
  have h₆ : G.waste.card ≤ G.pressure X' Y' := by unfold pressure;omega
  obtain ⟨τ,hτ,hcut⟩ := G.pick_rim (k*K) X' Y' hk
  have hE : G.Escapes (k*K) P X' Y' τ := by
    refine ⟨hr.toRegular,?_⟩
    intro i U he
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) hτ.le
    apply lt_of_le_of_lt (b:=span (k*K) k) (by unfold span;omega)
    exact he.exceeds hr.toRegular hb hc h (a.active.trans ha) (by unfold request;omega)
  unfold Supply.defect
  linarith only [h₅,he,hu,hcut,Nat.zero_le (k*r),Nat.zero_le (k*s),
    Nat.zero_le (k*(G.blocked (k*K)).card),Nat.zero_le (k*(G.readyLabels (k*K) X' Y').card),
    Nat.zero_le (k*(G.costly (k*K)).card),Nat.zero_le C.size,
    Nat.zero_le k,Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k G.waste_card.le,
    Nat.mul_le_mul_left k G.waste_card.ge,Nat.mul_le_mul_left k (G.ready_card (k*K) X' Y'),
    Nat.mul_le_mul_left k (hE.spire hr),Nat.mul_le_mul_left k (G.selected_count (k*K) X' Y')]

end QGCT.Quantum.Residual.Frame
