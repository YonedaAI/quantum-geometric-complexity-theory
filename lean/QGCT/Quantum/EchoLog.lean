module

public import QGCT.Quantum.EchoVariation
public import Mathlib.Data.Nat.Log

/-!
# One test family of logarithmic radius
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Token

variable {m r t h : ℕ} {C : Circuit signature (m*m) 1}

open scoped Classical


def depth (m : ℕ) := Nat.log 36 (m/176)

theorem depth_le (hm : 176 ≤ m) : 20*6^(depth m) ≤ m ∧ 88*Venue.palette 6 (depth m)*m ≤ m*m := by
  have h₁ : 6^(depth m)*6^(depth m) ≤ m/176 := by
    rw [← mul_pow]
    exact Nat.pow_log_le_self 36 (by omega)
  have h₀ : 6^(depth m) ≤ 6^(depth m)*6^(depth m) := Nat.le_mul_of_pos_right (6^(depth m)) (Nat.pow_pos (show 0 < 6 by decide))
  exact ⟨by omega,Nat.mul_le_mul_right _ (by unfold Venue.palette;omega)⟩

/-- A nonempty test family witnessing all the estimates simultaneously. -/
def chosen (C : Circuit signature (m*m) 1) (hm : 176 ≤ m) : Distant C (depth m) :=
  Classical.choice (distant C (by omega) (depth_le hm).1)

open Filter

theorem depth_ge (r : ℕ) : ∀ᶠ m in atTop, r ≤ depth m := by
  filter_upwards [eventually_ge_atTop (6^r*6^r*176)] with m hm
  rw [← mul_pow] at hm
  have h : 36^r ≤ m/176 := (Nat.le_div_iff_mul_le (by decide)).mpr hm
  exact (Nat.le_log_iff_pow_le (by decide) (ne_of_gt (lt_of_lt_of_le (Nat.pow_pos (by decide)) h))).mpr h

/-- Regardless of gate count or fanout, the sum of average local changes
is at least m² log₃₆(⌊m/176⌋)/88, with the logarithm rounded down,
even after m free bits of arbitrary advice. -/
theorem logarithmic (hm : 176 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m)))
    {Advice Symbol : Type} [Fintype Advice] [Fintype Symbol]
    {θ : (Labels m → Bool) → Advice} {z : (Labels m → Bool) → Site C → Symbol}
    (he : Fintype.card Advice ≤ 2^m)
    (hd : Describes ((chosen C hm).test.records C) θ z) :
    depth m*(m*m)*volume (Labels m) ≤ 88*∑ v, influence z v :=
  (chosen C hm).stable hc le_rfl hd he (depth_le hm).2

end QGCT.Quantum.Echo
