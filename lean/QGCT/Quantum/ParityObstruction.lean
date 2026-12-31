module

public import QGCT.Quantum.ParityStress

/-!
# Mode-independent failure of a size bound on residual sensitivity
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {m h d : ℕ} [NeZero m]
    {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (Labels m → Bool) → Advice}
    {z : (Labels m → Bool) → Fin (circuit (m*m)).size → Symbol}

open scoped Classical

theorem mode_stress (G : Grid m) (hm : 64 ≤ m) (u : Pulse.Modes m)
    (hd : Describes ((Pulse.play G (by omega) u).signals (circuit (m*m))) θ z)
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*(h+1) ≤ m*m) :
    (m*m)*(m*m*volume (Labels m)) ≤ 15488*(h+1)*∑ g, influence z g := by
  let _ := Pulse.row_ne (m:=m) (by omega)
  let H : Grid m := ⟨shift G.labeling u.1,Pulse.cycle G.σ u,Pulse.cyclic G.cyclic u⟩
  exact quadratic H hm hd he hh

/-- The same comparison continues to fail when prices are averaged over
the entire selector ensemble. Each selector may choose its own advice
and local encodings. The circuit has 4m²+1 gates and computes parity. -/
theorem average (G : Grid m) (hm : 64 ≤ m)
    {θ : Pulse.Modes m → (Labels m → Bool) → Advice}
    {z : Pulse.Modes m → (Labels m → Bool) → Fin (circuit (m*m)).size → Symbol}
    (hd : ∀ u, Describes ((Pulse.play G (by omega) u).signals (circuit (m*m))) (θ u) (z u))
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*(h+1) ≤ m*m) :
    Fintype.card (Pulse.Modes m)*((m*m)*(m*m*volume (Labels m))) ≤
      15488*(h+1)*∑ u, ∑ g, influence (z u) g := by
  have hs := sum_le_sum (s:=univ) fun u _ => mode_stress G hm u (hd u) he hh
  rw [sum_const,smul_eq_mul,card_univ,← mul_sum] at hs
  exact hs

/-- For any candidate constant B, even m bits of advice cannot guarantee
at most B times the number of gates in mean signal changes. -/
theorem exceeds (B : ℕ) (G : Grid m) (hm : 176+154880*B ≤ m)
    (hd : Describes (G.test.signals (circuit (m*m))) θ z)
    (he : Fintype.card Advice ≤ 2^m) :
    B*(circuit (m*m)).size*volume (Labels m) < ∑ g, influence z g := by
  have hp : 0 < m := by omega
  have hh : 88*(m+1) ≤ m*m := by have := Nat.mul_le_mul_right m (show 176 ≤ m by omega);omega
  have hl := quadratic G (by omega) hd he hh
  change B*(4*(m*m)+1)*volume (Labels m) < ∑ g, influence z g
  have h₁ : 15488*(m+1)*(B*(4*(m*m)+1)) < (m*m)*(m*m) := by
    have h₂ : 4*(m*m)+1 ≤ 5*(m*m) := by have := Nat.mul_pos hp hp;omega
    have h₃ : 154880*B*m < m*m := Nat.mul_lt_mul_of_pos_right (by omega) hp
    have h₄ := Nat.mul_le_mul (show m+1 ≤ 2*m by omega) (Nat.mul_le_mul_left B h₂)
    linarith only [h₄,Nat.mul_lt_mul_of_pos_right h₃ (Nat.mul_pos hp hp)]
  apply Nat.lt_of_mul_lt_mul_left (a:=15488*(m+1))
  linarith only [hl,Nat.mul_lt_mul_of_pos_right h₁ (volume_pos (Labels m))]

end QGCT.Quantum.Parity
