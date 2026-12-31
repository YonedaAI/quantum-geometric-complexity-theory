module

public import QGCT.Catalog.SATWitnessLaw

/-!
# Averaging short acceptance over the middle cuts

The total loss from discarding long accepting paths is bounded by
the time times snapshot width divided by the crossing threshold.
The bound uses the same ordinary coin trajectory at every cut.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

theorem cutoff (P : MultiTapePTM k Bool Q) (S j : ℕ) (w : List Bool) (i : Mark p q)
    (z : Point d) (u : BitString T) :
    (j:ℝ) * (ticket (answer P (pair p q w z) u = [true]) - ticket (short P S j w i z u))
    ≤ (↑(costBits k Q T S * (trace P w i z u).length : ℕ) : ℝ) := by
  unfold ticket short
  by_cases hu : answer P (pair p q w z) u = [true]
  · simp only [hu,ite_true,true_and]
    split
    · rw [sub_self,mul_zero]; exact Nat.cast_nonneg _
    · rename_i hh
      rw [sub_zero,mul_one]
      exact Nat.cast_le.mpr (not_lt.mp hh)
  simp [hu]
  positivity

theorem charge (P : MultiTapePTM k Bool Q) (p q S j : ℕ) (w : List Bool)
    (z : Point d) (u : BitString T) :
    ∑ i : Mark p q,
      (j:ℝ) * (ticket (answer P (pair p q w z) u = [true]) - ticket (short P S j w i z u))
      ≤ (↑(costBits k Q T S * T : ℕ) : ℝ) := by
  refine (sum_le_sum (fun i _ => cutoff P S j w i z u)).trans ?_
  rw [← Nat.cast_sum,Nat.cast_le,← mul_sum]
  refine Nat.mul_le_mul_left _ ?_
  exact (sum_scan (wall_inj d) P _ _).trans ((moves_le P _ _).trans_eq List.length_ofFn)

theorem losses (P : MultiTapePTM k Bool Q) (p q T S j : ℕ) (w : List Bool)
    (z : Point d) :
    (j:ℝ) * ((gapLength p q : ℝ)*rate P T (pair p q w z) true -
      ∑ i : Mark p q, chance P T S j w i z) ≤ (↑(costBits k Q T S * T : ℕ) : ℝ) := by
  have hs := sum_le_sum (s := univ) fun u _ =>
    charge P p q S j w z (T := T) u
  rw [sum_const,card_univ,nsmul_eq_mul,BitString.card] at hs
  rw [Nat.cast_pow,Nat.cast_ofNat] at hs
  conv at hs => lhs; rw [sum_comm]
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  unfold rate chance chanceOf
  rw [← sum_div,← mul_div_assoc,← sub_div,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^T)]
  exact hs

theorem retained (P : MultiTapePTM k Bool Q) (p q T S j : ℕ) (w : List Bool) (z : Point d)
    (hj : 0 < j) (ht : 6 * (costBits k Q T S*T) ≤ gapLength p q*j)
    (h : 2/3 ≤ rate P T (pair p q w z) true) :
    (Fintype.card (Mark p q) : ℝ) ≤ 2*∑ i : Mark p q, chance P T S j w i z := by
  have hu := losses P p q T S j w z
  have hv : (6:ℝ) * (↑(costBits k Q T S*T : ℕ) : ℝ) ≤ gapLength p q*(j:ℝ) :=
    by exact_mod_cast ht
  rw [Fintype.card_fin]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < j by positivity)
  nlinarith only [hu,hv,mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (gapLength p q:ℝ)*j)]


end Witness

end QGCT.Catalog.Split
