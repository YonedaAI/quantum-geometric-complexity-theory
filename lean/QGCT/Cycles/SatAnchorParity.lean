module

public import QGCT.Cycles.SatAnchorTruth

/-!
# An alternating witness reads the parity of the controls
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Anchor

open Cslib.Logic.PL
open QGCT.Catalog.Split (atom concat atom_length)
variable {B D : Description}

def stripe (k : ℕ) := delimit (List.replicate (2*k+2) false)

theorem stripe_length (k : ℕ) : (stripe k).length = 4*k+5 := by
  simp [stripe]
  omega

theorem stripe_time : ComputableInPolyTime stripe encUnary encBits := by
  unfold stripe
  fun_prop

theorem read_delimited (k i : ℕ) (w : List Bool) (hi : i < 2*k) :
    (delimit (List.replicate k false) ++ w).getD i false = decide (i%2 = 0) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [List.replicate_succ,delimit_cons,List.cons_append,List.cons_append]
    match i with
    | 0 | 1 => rfl
    | j+2 =>
      rw [List.getD_cons_succ,List.getD_cons_succ,ih j (by omega)]
      rw [show (j+2)%2 = j%2 by omega]

theorem stripe_read {k i : ℕ} (w : List Bool) (hi : i < 4*k+4) :
    (stripe k ++ w).getD i false = decide (i%2 = 0) :=
  read_delimited _ _ _ (by omega)

theorem parity_count (z : List Bool) : parityBit z = true ↔ z.count true % 2 = 1 := by
  induction z with
  | nil => simp [parityBit]
  | cons b z ih =>
    rw [parity_cons,List.count_cons]
    cases b
    · simpa using ih
    simp only [beq_self_eq_true,ite_true]
    cases h : parityBit z <;> simp [h] at ih ⊢ <;> omega

theorem odd_has_true {z : List Bool} (hz : z.count true % 2 = 1) : true ∈ z :=
  List.count_pos_iff.mp (by omega)

theorem striped (y z w : List Bool) :
    sat.check (pack y z,stripe z.length ++ w) = parityBit z := by
  have ht := pos_two y z
  have he : (formula y z).vars.idxOf 2 < 4*z.length+4 := by omega
  rw [Bool.eq_iff_iff,parity_count,sat_check,pack,cnfDecoder.decode_enc]
  change (formula y z).eval (SAT.assignment (formula y z) (stripe z.length ++ w)) = true ↔ _
  rw [formula_truth]
  unfold SAT.assignment
  rw [pos_zero,pos_one,stripe_read _ (by omega),stripe_read _ (by omega),stripe_read w he]
  simp only [decide_eq_false_iff_not]
  constructor
  · rintro ⟨_,_,h,_⟩
    omega
  exact fun h => ⟨rfl,by decide,by omega,odd_has_true h⟩

end Anchor

end PrefixGeometry

end QGCT.Cycles
