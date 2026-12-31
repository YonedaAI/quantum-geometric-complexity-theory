module

public import QGCT.Gap.TupleCellsLower
public import QGCT.Gap.TupleCellsUpper

/-!
# Controlling decoder overhead by the size of the partition

A sufficiently large equal split makes the shared address
setup cost an arbitrarily small fraction of the number of
cells. The threshold depends only on that fraction.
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


variable {j : ℕ}

def mass (d : ℕ) := 4^d

theorem mass_eq (d : ℕ) : mass d = 2^(d+d) := by rw [mass,← two_mul,pow_mul]; norm_num

theorem mass_sq (d : ℕ) : mass d = (2^d)^2 := by rw [mass_eq,pow_add,sq]

theorem quadratic (hd : 4 ≤ d) : d^2 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2 d]
    nlinarith

theorem slack_le (d : ℕ) : slack d ≤ 12*d*2^d := by
  have he : d ≤ 2^d*d := Nat.le_mul_of_pos_left _ (by positivity)
  have hh : 2^d*(d-1) ≤ 2^d*d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold slack setup
  linarith only [he,hh]

def threshold (j : ℕ) := (24*j)^4

theorem large (hj : 0 < j) (h : threshold j ≤ mass d) : 4 ≤ d := by
  by_contra! hd
  have h₁ : mass d ≤ 4^4 := Nat.pow_le_pow_right (by decide) hd.le
  have h₂ : 24^4 ≤ threshold j := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hj) _
  omega

theorem room (hj : 0 < j) (h : threshold j ≤ mass d) :
    2*j*slack d ≤ mass d := by
  have hd := large hj h
  have hh : (24*j)^2 ≤ 2^d := by
    by_contra! hn
    have hh : (2^d)^2 < ((24*j)^2)^2 := Nat.pow_lt_pow_left hn (by decide)
    rw [← mass_sq,← pow_mul] at hh
    exact h.not_gt hh
  have hu : (24*j)*d ≤ 2^d := by
    by_contra! hn
    have ht := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    rw [mul_pow] at ht
    exact ht.not_ge (by rw [sq (2^d)]; exact Nat.mul_le_mul hh (quadratic hd))
  apply (Nat.mul_le_mul_left (2*j) (slack_le d)).trans
  rw [mass_sq,sq]
  exact (show 2*j*(12*d*2^d) = (24*j*d)*2^d by ring).trans_le
    (Nat.mul_le_mul_right _ hu)

theorem mass_pos (d : ℕ) : 0 < mass d := by unfold mass; positivity

theorem count (f : BooleanFunction n) (d : ℕ) : (cells f (d+d)).ncard = mass d :=
  (size f _).trans (mass_eq d).symm

theorem small (f : BooleanFunction n) (hd : 0 < d) :
    maximumPrice (cells f (d+d)) ≤ maximumPrice {f} + (mass d:ℝ) + slack d := by
  have hh := (upper f hd).price
  rw [← mass_eq,Nat.cast_one,one_mul,Nat.cast_add,← add_assoc (maximumPrice {f})] at hh
  exact hh

theorem floor (f : BooleanFunction n) (hd : 0 < d) :
    (mass d:ℝ) ≤ maximumPrice (cells f (d+d)) := by
  have h := Terminal.base_price (paid f (show 2 ≤ d+d by omega))
  rwa [count] at h

end Cells

end QGCT.Gap.Tuple