module

public import QGCT.Consistency.Coupling

/-!
# The price of answering any 2^h columns correctly

A single machine may be arbitrarily inaccurate on the remaining
columns. Only its resource bounds and halting are used there. On
the chosen columns the required success probability is two thirds
for each input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Catalog.Split.Parity

namespace Panel

variable {u v : BitString d}

open Coins

variable {Y : Finset (BitString d)} {h a T S : ℕ} {Q : Type}
  {P : MultiTapePTM k Bool Q}

def Accurate (P : MultiTapePTM k Bool Q) (p q T : ℕ) (Y : Finset (BitString d)) :=
  ∀ z ∈ cells Y, 2/3 ≤ Coins.chance P T (input p q z)

theorem margin (hh : 16 ≤ h) {z : Point d}
    (hs : 2/3 ≤ Coins.chance P T (input p q z)) :
    (h:ℝ)*2^T ≤ 8*∑ u : BitString T, (↑(h-6) : ℝ)*(credit P p q z u - 1/2^3) := by
  have hv := (path_margin P p q T z).mp hs
  have hh' : (16:ℝ) ≤ h := by exact_mod_cast hh
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,BitString.card,
    Nat.cast_sub (by omega)]
  push_cast
  nlinarith [show (0:ℝ)<2^T by positivity,mul_le_mul_of_nonneg_left hv (by linarith : (0:ℝ) ≤ h-6),
    mul_le_mul_of_nonneg_right hh' (by positivity : (0:ℝ) ≤ 2^T)]

variable [Finite Q] (H : Bounds P d p q T S)
include H

theorem per_cut (r : Mark p q) (hh : 16 ≤ h) (hy : 2^h ≤ Y.card)
    (hs : Accurate P p q T Y) :
    volume Y*((h:ℝ)*2^T) ≤
      8*∑ z ∈ cells Y, ∑ u : BitString T, (Coins.charge P S r z u : ℝ) := by
  have hu := ordinary H r (by omega : 0 < h-6)
    (by rw [show h-6+2*3 = h by omega]; exact hy : 2^(h-6+2*3) ≤ Y.card)
  have hm := sum_le_sum (s := cells Y) fun z hz => margin hh (hs z hz)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem restricted (hh : 16 ≤ h) (hy : 2^h ≤ Y.card) (hs : Accurate P p q T Y) :
    gapLength p q*h ≤ 8*(costBits k Q T S*T) := by
  have hu := sum_le_sum (s := univ) fun r _ => per_cut H r hh hy hs
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_comm] at hu
  let b := costBits k Q T S*T
  have cap' (z : Point d) (u : BitString T) :
      ∑ r : Mark p q, (Coins.charge P S r z u : ℝ) ≤ (b:ℝ) := by
    rw [← Nat.cast_sum,Nat.cast_le]
    exact (Coins.spend P p q S z u).trans
      (Nat.mul_le_mul_left _ ((moves_le P _ _).trans_eq List.length_ofFn))
  have hw (z : Point d) :
      ∑ r : Mark p q, ∑ u : BitString T, (Coins.charge P S r z u : ℝ) ≤
        (2:ℝ)^T*b := by
    rw [sum_comm]
    have hh' := sum_le_sum (s := univ) fun u _ => cap' z u
    simpa only [sum_const,card_univ,nsmul_eq_mul,BitString.card,Nat.cast_pow,
      Nat.cast_ofNat] using hh'
  have hx := sum_le_sum (s := cells Y) fun z _ => hw z
  rw [sum_const,nsmul_eq_mul] at hx
  have he := hu.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hv := volume_pos hy
  have hf : (gapLength p q:ℝ)*h ≤ 8*(b:ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hv (by positivity : (0:ℝ)<2^T))
    unfold volume at *
    nlinarith only [he]
  exact_mod_cast hf


end Panel

end QGCT.Consistency
