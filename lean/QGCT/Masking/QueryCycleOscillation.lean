module

public import QGCT.Masking.QueryCycleScale
public import QGCT.Masking.QueryMomentBound
public import QGCT.Masking.NoiseEdits

/-!
# Parity sums of a uniform Boolean table

Flipping one input changes a translated product at its chosen point
and changes the full parity sum by at most twice the set size.
Pairing the two tables gives an even-moment recurrence with the
space size and the set size as the only dimension factors.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Oscillation

variable {n d k : ℕ} {S : Finset (BitString n)}

def parity (f : BooleanFunction n) (S : Finset (BitString n)) (a : BitString n) :=
  ∏ x ∈ S, sign (f (shift a x))

def total (S : Finset (BitString n)) (f : BooleanFunction n) :=
  ∑ a, parity f S a

theorem total_eq (S : Finset (BitString n)) (f : BooleanFunction n) :
    total S f = moment f (Recovery.labels S) :=
  sum_congr rfl fun a _ => (Recovery.labels_prod S (fun x => sign (f (shift a x)))).symm

theorem edits (S : Finset (BitString n)) (f g : BooleanFunction n) :
    |total S f - total S g| ≤ 2*(#S:ℝ)*Noise.edits f g := by
  have he := (Noise.tv_edits f g #S).entries #S le_rfl (Recovery.labels S)
  rw [← total_eq,← total_eq,← mul_div_assoc,← mul_assoc] at he
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^n)).mp he

theorem flip (f : BooleanFunction n) (i : BitString n) :
    |total S f - total S (swapAt i f)| ≤ 2*(#S:ℝ) := by
  have he : Noise.edits f (swapAt i f) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_cases h : x = i
    · by_cases e : y = i
      · exact h.trans e.symm
      simp [swapAt,e] at hy
    simp [swapAt,h] at hx
  exact (edits ..).trans (mul_le_of_le_one_right (by positivity) (by exact_mod_cast he))

theorem neg {x : BitString n} (hx : x ∈ S) (a : BitString n) (f : BooleanFunction n) :
    parity (swapAt (shift a x) f) S a = -parity f S a := by
  unfold parity
  rw [← mul_prod_erase _ _ hx,← mul_prod_erase _ (fun y => sign (f (shift a y))) hx]
  have he : sign (swapAt (shift a x) f (shift a x)) = -sign (f (shift a x)) := by
    cases h : f (shift a x) <;> simp [swapAt,h,sign]
  rw [he,neg_mul]
  apply congrArg (fun z => -(sign (f (shift a x)) * z))
  exact prod_congr rfl fun y hy => by
    have h : shift a y ≠ shift a x := fun he =>
      (mem_erase.mp hy).1 ((Rigidity.translate a).injective he)
    simp [swapAt,h]

theorem step (hs : S.Nonempty) (a : BitString n) (hd : Even d) :
    (∑ f, parity f S a * total S f ^ (d+1)) ≤
      (#S:ℝ) * ((d:ℝ)+1) * ∑ f, total S f ^ d := by
  obtain ⟨x,hx⟩ := hs
  let p (f : BooleanFunction n) := parity f S a * total S f ^ (d+1)
  let r (f : BooleanFunction n) := total S f ^ d
  let e := swapAt (shift a x)
  have he (f : BooleanFunction n) :
      p f + p (e f) ≤ (#S:ℝ)*((d:ℝ)+1)*(r f + r (e f)) := by
    let L := total S f
    let R := total S (e f)
    have hy := geom_sum₂_mul L R (d+1)
    simp only [Nat.add_sub_cancel] at hy
    have hh : |parity f S a| = 1 := by simp [parity,abs_prod,sign_abs]
    have hn : parity (e f) S a = -parity f S a := neg hx a f
    unfold p r
    rw [hn,neg_mul,← sub_eq_add_neg,← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul,hh,one_mul]
    change |L^(d+1)-R^(d+1)| ≤ (#S:ℝ)*((d:ℝ)+1)*(L^d+R^d)
    rw [← hy,abs_mul]
    apply (mul_le_mul (abs_sum_le_sum_abs ..) (flip f (shift a x))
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
    (∑ f, total S f ^ (2*(k+1))) ≤
      ((2:ℝ)^n * #S) * (2*k+1:ℝ) * ∑ f, total S f ^ (2*k) := by
  have he (f : BooleanFunction n) : total S f ^ (2*(k+1)) =
      ∑ a, parity f S a * total S f ^ (2*k+1) := by
    rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ',← sum_mul]
    rfl
  simp only [he]
  rw [sum_comm]
  apply (sum_le_sum fun a _ => step hs a (even_two_mul k)).trans
  rw [sum_const,card_univ,rows,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem uniform (hs : S.Nonempty) (k : ℕ) :
    (∑ f, total S f ^ (2*k)) ≤
      ((2:ℝ)^n * #S * (2*k))^k * Fintype.card (BooleanFunction n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : (2:ℝ)^n * #S * (2*k+1) ≤ 2^n * #S * (2*((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have ht : (2:ℝ)^n * #S * (2*k) ≤ 2^n * #S * (2*((k:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply (recurrence hs k).trans
    rw [Nat.cast_succ,pow_succ',mul_assoc _ (_ ^ k)]
    exact mul_le_mul hu (ih.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ht _) (by positivity)))
      (sum_nonneg fun _ _ => (even_two_mul k).pow_nonneg _) (by positivity)

end Coherent.Oscillation

end QGCT.Masking
