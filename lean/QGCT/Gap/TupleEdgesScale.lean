module

public import QGCT.Gap.TupleEdgesBuild

/-!
# An additive cube-root error over the pair lower bound

Take d=floor(k/6) and use g=k-4d group bits. The number
of groups is at most ten times 2^d and their tags cost
at most 32 times 4^d. All costs except the endpoint ANDs
and output ANDs are bounded at the cube-root scale.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


theorem tight (g d : ℕ) :
    groups g * (2^d*2^d) ≤ Nat.sqrt (2*2^(arity g d)) + 2*4^d := by
  have h : Nat.sqrt (2*2^g)*(2^d*2^d) ≤ Nat.sqrt (2*2^(arity g d)) := by
    rw [Nat.le_sqrt,arity,pow_add 2 g,pow_add 2 (d+d),pow_add]
    have hi := Nat.mul_le_mul_right ((2^d*2^d)*(2^d*2^d)) (Nat.sqrt_le (2*2^g))
    linarith only [hi]
  rw [groups,add_mul,show 4^d = (2:ℕ)^d*2^d by rw [← mul_pow]; rfl]
  exact Nat.add_le_add_right h _

theorem tags_le (hg : g ≤ 2*d+5) : 2^g ≤ 32*4^d := by
  apply (Nat.pow_le_pow_right (show 0 < 2 by decide) hg).trans_eq
  rw [pow_add,pow_mul,mul_comm]
  rfl

theorem groups_le (hg : g ≤ 2*d+5) : groups g ≤ 10*2^d := by
  have hm : Nat.sqrt (2*2^g) ≤ 8*2^d := by
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt,Nat.succ_eq_add_one]
    have he : 4^d = (2:ℕ)^d*2^d := by rw [← mul_pow]; rfl
    have hh := tags_le hg
    rw [he] at hh
    linarith only [hh,Nat.zero_le (2^d)]
  have : 0 < 2^d := by positivity
  unfold groups
  omega

theorem scale (hg : g ≤ 2*d+5) :
    fee g (groups g) d ≤ Nat.sqrt (2*2^(arity g d)) + 254*4^d := by
  have hu : 2^d ≤ 4^d := Nat.pow_le_pow_left (by decide) _
  have hh : 6*groups g*2^d ≤ 60*4^d := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (groups_le hg))).trans_eq
    rw [show 4^d = (2:ℕ)^d*2^d by rw [← mul_pow]; rfl]
    ring
  have := tight g d
  have := tags_le hg
  have := groups_le hg
  unfold fee
  omega

def error (k : ℕ) := 254*4^(k/6)

theorem library_cost (k : ℕ) :
    poolCost (library k) ≤ 2^k + Nat.sqrt (2*2^k) + error k := by
  let d := k/6
  let g := k-4*d
  have hg : g ≤ 2*d+5 := by unfold g d; omega
  have he : arity g d = k := by unfold arity g d; omega
  have hh := (cost g d).trans (Nat.add_le_add_left (scale hg) _)
  rw [he,← add_assoc] at hh
  exact hh

end Edges

end Cells

end QGCT.Gap.Tuple