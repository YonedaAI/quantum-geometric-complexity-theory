module

public import QGCT.Masking.QueryTaggedDetector

/-!
# Parity sums over an arbitrary set of shifts

The even-moment estimate scales with the number of shifts actually
used. This gives square-root cancellation on the edit terms without
any regularity assumptions on the shape of the edit set.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Noise
open scoped Classical

namespace Coherent.Tagged.Restricted

variable {n d k : ℕ} {S : Finset (BitString n)} (W : Finset (BitString n))

def total (S : Finset (BitString n)) (f : BooleanFunction n) :=
  ∑ a ∈ W, Oscillation.parity f S a

theorem flip (f : BooleanFunction n) (i : BitString n) :
    |total W S f - total W S (swapAt i f)| ≤ 2*(#S:ℝ) := by
  let D := S.image (shift i)
  rw [total,total,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have hh (a : BitString n) : |Oscillation.parity f S a - Oscillation.parity (swapAt i f) S a| ≤
      2*(if a ∈ D then 1 else 0) := by
    split
    · apply (abs_sub _ _).trans
      norm_num [Oscillation.parity,abs_prod,sign_abs]
    next ha =>
      have ht : Oscillation.parity (swapAt i f) S a = Oscillation.parity f S a := by
        apply prod_congr rfl
        intro x hx
        have hn : shift a x ≠ i := by
          intro he
          apply ha
          refine mem_image.mpr ⟨x,hx,?_⟩
          rw [shift_comm i,← he,shift_comm a x,shift_twice]
        simp [swapAt,hn]
      simp [ht]
  apply (sum_le_sum fun a _ => hh a).trans
  rw [← mul_sum,sum_boole]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    ((card_le_card (show W.filter (· ∈ D) ⊆ D from fun _ h => (mem_filter.mp h).2)).trans
      card_image_le)) (by norm_num)

theorem step (hs : S.Nonempty) (a : BitString n) (hd : Even d) :
    (∑ f, Oscillation.parity f S a * total W S f ^ (d+1)) ≤
      (#S:ℝ) * ((d:ℝ)+1) * ∑ f, total W S f ^ d := by
  obtain ⟨x,hx⟩ := hs
  let p (f : BooleanFunction n) := Oscillation.parity f S a * total W S f ^ (d+1)
  let r (f : BooleanFunction n) := total W S f ^ d
  let e := swapAt (shift a x)
  have he (f : BooleanFunction n) :
      p f + p (e f) ≤ (#S:ℝ)*((d:ℝ)+1)*(r f + r (e f)) := by
    let L := total W S f
    let R := total W S (e f)
    have hy := geom_sum₂_mul L R (d+1)
    simp only [Nat.add_sub_cancel] at hy
    have hh : |Oscillation.parity f S a| = 1 := by simp [Oscillation.parity,abs_prod,sign_abs]
    have hn : Oscillation.parity (e f) S a = -Oscillation.parity f S a := Oscillation.neg hx a f
    unfold p r
    rw [hn,neg_mul,← sub_eq_add_neg,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul,hh,one_mul]
    change |L^(d+1)-R^(d+1)| ≤ (#S:ℝ)*((d:ℝ)+1)*(L^d+R^d)
    rw [← hy,abs_mul]
    apply (mul_le_mul (abs_sum_le_sum_abs ..) (flip W f (shift a x))
      (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)).trans
    simp only [abs_mul,abs_pow]
    have hu := Binary.difference_bound |L| |R| hd
    rw [hd.pow_abs,hd.pow_abs] at hu
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) #S)]
  have h (q : BooleanFunction n → ℝ) : ∑ f, q (e f) = ∑ f, q f :=
    Equiv.sum_comp ((swapAt_inv _).toPerm _) _
  have hh := sum_le_sum (s := univ) (fun f _ => he f)
  rw [sum_add_distrib,h,← mul_sum,sum_add_distrib,h] at hh
  change ∑ f, p f ≤ (#S:ℝ) * ((d:ℝ)+1) * ∑ f, r f
  linarith only [hh]

theorem recurrence (hs : S.Nonempty) (k : ℕ) :
    (∑ f, total W S f ^ (2*(k+1))) ≤
      ((#W:ℝ) * #S) * (2*k+1:ℝ) * ∑ f, total W S f ^ (2*k) := by
  have he (f : BooleanFunction n) : total W S f ^ (2*(k+1)) =
      ∑ a ∈ W, Oscillation.parity f S a * total W S f ^ (2*k+1) := by
    rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ',← sum_mul]
    rfl
  simp only [he]
  rw [sum_comm]
  apply (sum_le_sum fun a _ => step W hs a (even_two_mul k)).trans
  rw [sum_const,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem uniform (hs : S.Nonempty) (k : ℕ) :
    (∑ f, total W S f ^ (2*k)) ≤
      ((#W:ℝ) * #S * (2*k))^k * Fintype.card (BooleanFunction n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : (#W:ℝ) * #S * (2*k+1) ≤ (#W:ℝ) * #S * (2*((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have ht : (#W:ℝ) * #S * (2*k) ≤ (#W:ℝ) * #S * (2*((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply (recurrence W hs k).trans
    rw [Nat.cast_succ,pow_succ',mul_assoc _ (_ ^ k)]
    exact mul_le_mul hu (ih.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity)))
      (sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _) (by positivity)

end Coherent.Tagged.Restricted

end QGCT.Masking
