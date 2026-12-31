module

public import QGCT.Gap.TupleSquareWitness

/-!
# A uniform square root lower bound

Given M required outputs and k usable input wires, a
certifying pair system forces price at least
M + floor(sqrt(2M))/2 − k − 1/4.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem fraction (r : ℕ) :
    2*(r:ℝ) ≤ 4*((r:ℝ)^2 / (2*r+1)) + 1 := by
  rw [← mul_div_assoc]
  have h : (0:ℝ) < 2*r+1 := by positivity
  rw [← sub_le_iff_le_add,le_div_iff₀ h]
  nlinarith

theorem root (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) :
    4*(E.ncard:ℝ) + 2*Nat.sqrt (2*E.ncard) ≤ 4*(maximumPrice E + k) + 1 := by
  have hh := bound he hd hf hi (Nat.sqrt (2*E.ncard))
  have hm : Nat.sqrt (2*E.ncard) ^ 2 ≤ 2*E.ncard := by rw [sq]; exact Nat.sqrt_le _
  rw [min_eq_left hm,Nat.cast_pow] at hh
  linarith [fraction (Nat.sqrt (2*E.ncard))]

theorem rounded (he : Disjoint E (inputs n)) (hd : Disjoint E H)
    (hf : Certifies E H f) (hi : tally H (inputs n) ≤ k) :
    2*E.ncard + Nat.sqrt (2*E.ncard) ≤ 2*(poolCost E + k) := by
  have hh := (root he hd hf hi).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (Voting.maximum_cost E) (k:ℝ)) (by norm_num : (0:ℝ) ≤ 4)) 1)
  have hm : 4*E.ncard + 2*Nat.sqrt (2*E.ncard) ≤ 4*(poolCost E + k) + 1 := by
    exact_mod_cast hh
  omega

end Square

end QGCT.Gap.Tuple