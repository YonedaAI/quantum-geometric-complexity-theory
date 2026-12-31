module

public import QGCT.Quantum.ParityObstruction

/-!
# Two low bits of the raw Hamming weight
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Counter

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

def count (x : BitString n) := ∑ i, (x i).toNat

def initial (x : BitString n) (k : ℕ) :=
  ∑ i : Fin n, if i.val < k then (x i).toNat else 0

lemma full (x : BitString n) : initial x n = count x :=
  sum_congr rfl fun i _ => ite_eq_left i.isLt

variable [NeZero n]

def high (x : BitString n) : ℕ → Bool
  | 0 => false
  | k+1 => high x k ^^ (scan x k && x (Fin.ofNat n k))

lemma initial_step (x : BitString n) (hk : k < n) :
    initial x (k+1) = initial x k + (x (Fin.ofNat n k)).toNat := by
  let i := Fin.ofNat n k
  have hi : i.val = k := Nat.mod_eq_of_lt hk
  have he (j : Fin n) : (if j.val < k+1 then (x j).toNat else 0) =
      (if j.val < k then (x j).toNat else 0) + (if i = j then (x i).toNat else 0) := by
    by_cases h : i = j
    · subst j
      simp [hi]
    simp only [ite_eq_right h,add_zero]
    have := mt Fin.ext h
    split <;> split <;> omega
  unfold initial
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _)]

lemma digits (x : BitString n) (hk : k ≤ n) :
    initial x k % 4 = (scan x k).toNat + 2*(high x k).toNat := by
  induction k with
  | zero => simp [initial,scan,high]
  | succ k ih =>
    have h := ih (by omega)
    rw [initial_step _ hk,scan,high]
    cases hs : scan x k <;> cases hh : high x k <;> cases he : x (Fin.ofNat n k) <;>
      simp [hs,hh] at h ⊢ <;> omega

def lowBit (k : ℕ) := decide (k % 2 = 1)
def highBit (k : ℕ) := decide (2 ≤ k % 4)

lemma compare (x : BitString n) (k : ℕ) :
    ((scan x n == lowBit k) && (high x n == highBit k)) =
      decide (count x % 4 = k % 4) := by
  have h := digits x le_rfl
  rw [full] at h
  apply Bool.eq_iff_iff.mpr
  cases hs : scan x n <;> cases hh : high x n <;>
    simp [hs,hh,lowBit,highBit] at h ⊢ <;> omega

end QGCT.Quantum.Counter
