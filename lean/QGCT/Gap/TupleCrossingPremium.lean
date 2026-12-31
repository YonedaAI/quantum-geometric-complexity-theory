module

public import QGCT.Gap.TupleCrossingTwo

/-!
# Bounding the construction overhead uniformly in the four residue classes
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


namespace Crossing

open Edges (Pair Scheme arity tag part)

variable {g G H : ℕ}

variable {u v : BitString (arity g d)} {i j : Fin G} {s b c : Bool}

variable {P : Plan g G}


def linear (G H : ℕ) := 40+44*G+6*H

def fixed (g G H : ℕ) := (13+4*G)*2^g+36*G+2*H+4

theorem expansion (g G H d : ℕ) :
    premium g G H d = (2*G+H)*4^d + linear G H * 2^d + fixed g G H := by
  rw [show 4^d = (2:ℕ)^d*2^d by rw [← mul_pow]; rfl]
  unfold premium bankFee prep tailFee linear fixed
  ring

theorem lower_side (hd : 20 ≤ d) : 1048576 ≤ 2^d :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hd

theorem allowance (hd : 20 ≤ d) (hg : g ≤ 23) (hG : G ≤ 2400) (hH : H ≤ 3400) :
    premium g G H d ≤ (2*G+H+1)*4^d := by
  have hl : linear G H ≤ 200000 := by unfold linear; omega
  have hf : fixed g G H ≤ 200000000000 := by
    have hh := Nat.mul_le_mul (show 13+4*G ≤ 10000 by omega) (Nat.pow_le_pow_right
      (show 0 < 2 by decide) hg)
    unfold fixed
    omega
  have he : 4^d = (2:ℕ)^d*2^d := by rw [← mul_pow]; rfl
  have hh := Nat.mul_le_mul_right (2^d) (lower_side hd)
  have hi := Nat.mul_le_mul_right (2^d) hl
  have := lower_side hd
  rw [expansion,add_mul (2*G+H),one_mul,he]
  omega

theorem smaller (hd : 20 ≤ d) (hg : g ≤ 23) : arity g d ≤ 4^d := by
  have h₁ : d < 2^d := Nat.lt_two_pow_self
  have h₂ := lower_side hd
  have h₃ := Nat.mul_le_mul_right (2^d) h₂
  rw [show 4^d = (2:ℕ)^d*2^d by rw [← mul_pow]; rfl]
  unfold arity
  omega

end Crossing

end Cells

end QGCT.Gap.Tuple