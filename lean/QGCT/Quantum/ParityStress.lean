module

public import QGCT.Quantum.ParitySupply

/-!
# A quantitative obstruction to charging the observed variation by size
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

theorem stress (G : Grid m) (hm : 64 ≤ m)
    (hd : Describes (G.test.signals (circuit (m*m))) θ z)
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*d*(h+1) ≤ m*m) :
    d*(m*m*volume (Labels m)) ≤ 88*∑ g, influence z g := by
  by_cases hz : d = 0
  · simp [hz]
  let _ : NeZero d := ⟨hz⟩
  rw [Nat.mul_succ] at hh
  obtain ⟨S,hS,hg⟩ := supply G hm (d:=d) (by omega)
  exact lower hg hS (Pulse.paired_data G.labeling G.cyclic)
    (second_inj G.labeling G.σ) hd he (by omega)

private lemma rounding {n h : ℕ} (hh : 88*(h+1) ≤ n) :
    ∃ d, 88*d*(h+1) ≤ n ∧ n ≤ 176*(h+1)*d := by
  let d := n/(88*(h+1))
  have h₀ : 0 < 88*(h+1) := by omega
  have h₁ : 1 ≤ d := (Nat.le_div_iff_mul_le h₀).mpr (by simpa)
  have h₂ : d*(88*(h+1)) ≤ n := Nat.div_mul_le_self _ _
  have h₃ : n < (d+1)*(88*(h+1)) := (Nat.div_lt_iff_lt_mul h₀).mp (Nat.lt_succ_self _)
  exact ⟨d,by linarith only [h₂],by linarith only [h₃,Nat.mul_le_mul_right (h+1) h₁]⟩

/-- One fixed circuit, all vertex labelings and all cyclic modes. Write N=m².
Every residual description after h free common bits costs at least
N²/(15488(h+1)) mean gate changes for 88(h+1) ≤ N. -/
theorem quadratic (G : Grid m) (hm : 64 ≤ m)
    (hd : Describes (G.test.signals (circuit (m*m))) θ z)
    (he : Fintype.card Advice ≤ 2^h) (hh : 88*(h+1) ≤ m*m) :
    (m*m)*(m*m*volume (Labels m)) ≤ 15488*(h+1)*∑ g, influence z g := by
  obtain ⟨d,h₁,h₂⟩ := rounding hh
  have ht := stress G hm hd he h₁
  linarith only [Nat.mul_le_mul_left (m*m*volume (Labels m)) h₂,
    Nat.mul_le_mul_left (h+1) ht]

end QGCT.Quantum.Parity
