module

public import QGCT.Quantum.CounterEntropyFork

/-!
# Half of all words contribute in every open coordinate
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.CounterEntropy

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Parity
open QGCT.Quantum.Nonlinear

variable {n m k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {P Q : (J → Bool) → Bool} {i j : J}
    {a a' : J → Bool} {b : Bool} {A B S : Finset J}

variable [Fintype J]

lemma Fork.directional_le (h : Fork P Q A j) (hi : i ∈ A) (b : Bool) :
    volume J ≤ 2*directional (bond b P Q) i := by
  let D (x) := paid (fun y (_ : Unit) => bond b P Q y) x i ()
  have hD (x) (hx : Q x ≠ b) : D x = 1 := by simp [D,paid,h.change hi hx]
  let σ : Perm (J → Bool) :=
    (show Function.Involutive (fun x : J → Bool => Echo.flip x j) from fun x =>
      Echo.flip_flip x j).toPerm
  have hh (x : J → Bool) : 1 ≤ D x + D (σ x) := by
    by_cases e : Q x = b
    · have he : Q (σ x) ≠ b := e ▸ (h.right x).2
      rw [hD _ he]
      omega
    rw [hD _ e]
    omega
  have hs := sum_le_sum (s:=univ) fun x _ => hh x
  rw [sum_const,card_univ,smul_eq_mul,mul_one,sum_add_distrib,Equiv.sum_comp σ D,← two_mul] at hs
  exact hs

lemma Fork.weight_le (h : Fork P Q A j) (b : Bool) :
    A.card*volume J ≤ 2*weight (bond b P Q) := by
  have hs := sum_le_sum (s:=A) fun i hi => h.directional_le hi b
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  rw [weight_eq]
  exact hs.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

lemma Fork.above (h : Fork P Q A j) (b : Bool) (hd : 2*d < A.card) :
    d*volume J < weight (bond b P Q) := by
  linarith only [h.weight_le b,Nat.mul_lt_mul_of_pos_right hd (volume_pos J)]


end QGCT.Quantum.CounterEntropy
