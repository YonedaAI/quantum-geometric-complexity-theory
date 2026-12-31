module

public import QGCT.Catalog.Rename
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Conditional prefix rotations

Pack the ones among the first j bits at the front of the word, preserving
the unprocessed suffix. Increasing j by one changes the word by a single
prefix rotation, chosen by the original input bit. At the last stage
there are at most m+1 possible words.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

variable {j : ℕ}

def weight : ℕ → BitString m → ℕ
  | 0, _ => 0
  | j+1, x =>
      if h : j < m then if x ⟨j,h⟩ then weight j x + 1 else weight j x
      else weight j x

theorem weight_le (j : ℕ) (x : BitString m) : weight j x ≤ j := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight]
    split_ifs <;> omega

theorem weight_false {x : BitString m} (i : Fin m) (hx : x i = false) :
    weight (i.val+1) x = weight i.val x := by simp [weight,hx]

theorem weight_true {x : BitString m} (i : Fin m) (hx : x i = true) :
    weight (i.val+1) x = weight i.val x + 1 := by simp [weight,hx]

def mark (m k : ℕ) : BitString m := fun i => decide (i.val < k)

def pack (j : ℕ) (x : BitString m) : BitString m :=
  fun i => if i.val < j then mark m (weight j x) i else x i

theorem pack_zero (x : BitString m) : pack 0 x = x := by
  funext i
  simp [pack]

theorem pack_all (x : BitString m) : pack m x = mark m (weight m x) := by
  funext i
  simp [pack]

theorem pack_false {x : BitString m} (j : Fin m) (hx : x j = false) :
    pack (j.val+1) x = pack j.val x := by
  funext i
  have := weight_le j.val x
  rcases lt_trichotomy i j with h|rfl|h
  · simp [pack,weight_false j hx,show i.val < j.val by omega,show i.val < j.val+1 by omega]
  · simp [pack,mark,weight_false i hx,hx,Nat.not_lt.mpr this]
  simp [pack,show ¬ i.val < j.val by omega,show ¬ i.val < j.val+1 by omega]

theorem pack_true {x : BitString m} (j : Fin m) (hx : x j = true) :
    pack (j.val+1) x ∘ j.cycleRange = pack j.val x := by
  funext i
  have := j.neZero
  rcases lt_trichotomy i j with h|rfl|h
  · simp only [Function.comp_apply,pack,mark,Fin.coe_cycleRange_of_lt h,weight_true j hx]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    simp
  · simp [pack,mark,Fin.cycleRange_self,weight_true i hx,hx]
  simp [pack,Fin.cycleRange_of_gt h,show ¬ i.val < j.val by omega,
    show ¬ i.val < j.val+1 by omega]

theorem pack_step (x : BitString m) (j : Fin m) :
    pack (j.val+1) x = if x j then pack j.val x ∘ j.cycleRange.symm else pack j.val x := by
  cases hx : x j with
  | false => exact pack_false j hx
  | true =>
    simp only [ite_true]
    rw [← pack_true j hx]
    funext i
    simp

/-- Undoing a rotation supplies the auxiliary wire on the entire cube.
On the active branch it supplies the required arguments as well. -/
def unwind (j : Fin m) (x : BitString m) := pack (j.val+1) x ∘ j.cycleRange

theorem unwind_wire (f : BooleanFunction m) (j : Fin m) :
    rename j.cycleRange.symm f ∘ unwind j = f ∘ pack (j.val+1) := by
  funext x
  simp [rename,unwind,Function.comp_def]

theorem unwind_value (f : BooleanFunction m) (j : Fin m) (x : BitString m) :
    f (pack j.val x) =
      if x j then f (unwind j x) else f (pack (j.val+1) x) := by
  cases hx : x j with
  | false => simp [pack_false j hx]
  | true => simp [unwind,pack_true j hx]

end Auxiliary

end QGCT.Catalog
