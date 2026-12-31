module

public import QGCT.Masking.QueryCycleNetwork

/-!
# A single labelled contraction of the unpadded coefficient tensor

Apply an even power of a labelled empirical correlation to every
c-fold XOR row. Summing over translation tuples gives a contraction
against the c-th entrywise power of the ordinary sign moments, with
no constant row, additional tag bit or sign choice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Cycles

variable {n c m k : ℕ} {f g : BooleanFunction n}

theorem row_sign (f : BooleanFunction n) (a : Fin c → BitString n) (x : BitString n) :
    sign (row f c a x) = ∏ i, sign (translates f (a i) x) := by
  induction c with
  | zero => simp [row,sign]
  | succ c ih =>
    rw [Fin.prod_univ_succ,← ih,row,Noise.combine]
    cases translates f (a 0) x <;> cases row f c (fun i => a i.succ) x <;> norm_num [sign]

theorem row_moment (f : BooleanFunction n) (c : ℕ) (xs : Fin m → BitString n) :
    ∑ a : Fin c → BitString n, ∏ i, sign (row f c a (xs i)) = moment f xs ^ c := by
  have he := Fintype.prod_sum (fun (_ : Fin c) (a : BitString n) =>
    ∏ i, sign (translates f a (xs i)))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  rw [show moment f xs ^ c = _ from he]
  exact sum_congr rfl fun _ _ => by simp_rw [row_sign]; exact prod_comm

def energy (c k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n) (g : BooleanFunction n) :=
  ∑ a, (correlation u z (row g c a) (origin n))^(2*k)

def contract (k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (T : (Fin (2*k) → BitString n) → ℝ) :=
  ∑ i : Fin (2*k) → Fin m, (∏ j, sign (u (z (i j)))) * T (z ∘ i)

theorem energy_eq (c k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (g : BooleanFunction n) :
    energy c k u z g = contract k u z (fun xs => moment g xs ^ c) := by
  have he (a) : (correlation u z (row g c a) (origin n))^(2*k) =
      ∑ i : Fin (2*k) → Fin m, (∏ j, sign (u (z (i j)))) *
        ∏ j, sign (row g c a (z (i j))) := by
    have hh := Fintype.prod_sum (fun (_ : Fin (2*k)) (t : Fin m) =>
      sign (u (z t)) * sign (row g c a (z t)))
    simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,correlation,shift_origin] using hh
  simp only [energy,he,contract]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← mul_sum,← row_moment]; rfl

theorem energy_nonneg (c k : ℕ) (u : BooleanFunction n) (z : Fin m → BitString n)
    (g : BooleanFunction n) : 0 ≤ energy c k u z g :=
  sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _

theorem energy_self (a : Fin c → BitString n) (f : BooleanFunction n)
    (z : Fin m → BitString n) :
    (m:ℝ)^(2*k) ≤ energy c k (row f c a) z f := by
  rw [← at_origin (row f c a) z]
  exact single_le_sum (f := fun j => (correlation (row f c a) z (row f c j) (origin n))^(2*k))
    (fun _ _ => (even_two_mul k).pow_nonneg _) (mem_univ a)

end Coherent.Cycles

end QGCT.Masking
