module

public import QGCT.Quantum.TowerChecks

/-!
# Recovering a large set of eligible local transmissions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i : Fin n}
    {g h : Fin C.size} {p : Wire n C.size} {b : Bool}

open scoped Classical

variable {Y : Finset (Fin C.size)}

variable {S : Finset (Fin n)}

variable {U : Finset (Fin C.size)}
variable {J B : Finset (Fin C.size)}

variable {τ : ℕ}

theorem Escapes.structural_two (a : D.Escapes k P X Y τ) (b : D.Dense k P X Y 2) :
    11*(D.selected k X Y).card ≤ 3*D.live.card + 8*(D.singles k X Y).card +
      5*(D.heavy k).card + 3*(D.rim k X Y τ).card + 3 := by
  have h₁ := a.leaves
  have h₂ := a.outer
  have h₃ := b.chamber_cost (by decide) τ
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  omega

end QGCT.Quantum.Residual.Frame

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m k K P : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {S X : Finset (Fin (m*m))} {g h : Fin C.size}
    {B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}
    {Y : Finset (Fin C.size)}

open scoped Classical

variable {A : Finset (Fin (m*m))} {D G : Frame C A π}

def request (k K : ℕ) := 2*(k*K*K)+2+Fence.allowance K (k*K) (span (k*K) k)

private lemma outer_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*(A+B) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK]

theorem Halt.ready (a : D.Halt G P 2 X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B (request k K)) (ha : D.active ⊆ eligible B)
    (hK : P ≤ K) (hk : 0 < k)
    (hu : k*G.pressure X Y ≤ 14*C.size+k) :
    11*k*G.active.card ≤ 3*k*G.mass.card + 8*k*(G.readyLabels (k*K) X Y).card +
      150000*C.size + 22000*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : G.Bound K := fun g => (a.bound g).trans hK
  have hx : G.bounded K := fun g => (a.bounded g).trans hK
  have hr : G.Dense (k*K) P X Y 2 := a.dense_on hc h (a.active.trans ha)
    (by unfold request;have := Nat.mul_le_mul_left (k*K) hK;omega)
  have h₅ := outer_cost h₂ (G.cost_bound (k*K) hx h₂)
  have h₆ : G.waste.card ≤ G.pressure X Y := by unfold pressure;omega
  obtain ⟨τ,hτ,hcut⟩ := G.pick_rim (k*K) X Y hk
  have hE : G.Escapes (k*K) P X Y τ := by
    refine ⟨hr.toRegular,?_⟩
    intro i U he
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) hτ.le
    apply lt_of_le_of_lt (b:=span (k*K) k) (by unfold span;omega)
    exact he.exceeds hr.toRegular hb hc h (a.active.trans ha) (by unfold request;omega)
  linarith only [h₅,hu,hcut,Nat.zero_le (k*(G.costly (k*K)).card),Nat.zero_le C.size,
    Nat.zero_le k,Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k G.waste_card.le,
    Nat.mul_le_mul_left k G.waste_card.ge,Nat.mul_le_mul_left k (G.ready_card (k*K) X Y),
    Nat.mul_le_mul_left k (hE.structural_two hr),Nat.mul_le_mul_left k (G.selected_count (k*K) X Y)]

end QGCT.Quantum.Residual.Frame
