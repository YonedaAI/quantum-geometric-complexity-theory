module

public import QGCT.Quantum.PulseLoad

/-!
# A uniform finite tradeoff for every base labeling
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m A r h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical

abbrev Modes (m : ℕ) := Mode (rows m) (columns m)

lemma row_ne (hm : 32 ≤ m) : NeZero (rows m) := ⟨by unfold rows;omega⟩

def play (G : Grid m) (hm : 32 ≤ m) (u : Modes m) :
    Test (directedHamiltonian m) (Labels m) :=
  let _ := row_ne hm
  table G.labeling G.cyclic u

theorem grids (hm : 32 ≤ m) : Nonempty (Grid m) :=
  by
    obtain ⟨h,_,_⟩ := sizes hm
    obtain ⟨σ,hσ,_⟩ := (univ : Finset (Fin (columns m))).exists_cycleOn
    rw [coe_univ] at hσ
    exact ⟨⟨Fintype.equivFinOfCardEq (by
      rw [Token.card,Fintype.card_fin,Fintype.card_fin,h]),σ,hσ⟩⟩

lemma modes_pos (hm : 32 ≤ m) : 0 < Fintype.card (Modes m) := by
  let _ := row_ne hm
  exact Fintype.card_pos

def colors (A r : ℕ) := 176*(A*4^r)

private lemma arithmetic {g n A r k : ℕ} (hk : n ≤ 22*k) (hg : g ≤ A*n)
    (hr : 7744*(A*4^r) ≤ n) :
    16*(g*4^r) ≤ k*k ∧ 8*(g*4^r) ≤ colors A r*k := by
  have h₁ := Nat.mul_le_mul_right (4^r) hg
  constructor
  · linarith only [h₁,Nat.mul_le_mul_right n hr,Nat.mul_le_mul hk hk]
  unfold colors
  linarith only [h₁,Nat.mul_le_mul_left (A*4^r) hk]

/-- Every base labeling has a majority of parameter values on which
the gate-only sensitivity bound holds simultaneously for all dictionaries. -/
theorem majority_ready (G : Grid m) (hm : 32 ≤ m) (hA : 0 < A) (hg : C.size ≤ A*(m*m))
    (hr : 7744*(A*4^r) ≤ m*m) :
    ∃ U : Finset (Modes m), Fintype.card (Modes m) ≤ 2*U.card ∧
      ∀ u ∈ U, Ready C (play G hm u) r (colors A r) := by
  let _ := row_ne hm
  obtain ⟨_,hb,hk⟩ := sizes hm
  obtain ⟨h₁,h₂⟩ := arithmetic hk hg hr
  have hp : 0 < colors A r := Nat.mul_pos (by decide) (Nat.mul_pos hA (Nat.pow_pos (by decide)))
  exact rich G.labeling G.cyclic hp hb hk h₁ h₂

end QGCT.Quantum.Pulse
