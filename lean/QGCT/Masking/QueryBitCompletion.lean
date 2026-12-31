module

public import QGCT.Masking.QueryBitLower

/-!
# Completing a partial truth table to a high price

Unlike the free coordinates in the quantum lower bound, the unspecified
entries of a classical certificate can be chosen to favor the high
value. Choose the better orientation on each disjoint translated copy.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Binary

variable {n m t : ℕ} {z : Fin m → BitString n} {R : Finset (BitString n)}
  {S : Finset (BitString n)} {α : ℝ}

def fixedSum (u g : BooleanFunction n) (z : Fin m → BitString n) (S : Finset (BitString n))
    (a : BitString n) : ℝ :=
  ∑ i, if shift a (z i) ∈ S then sign (u (z i)) * sign (g (shift a (z i))) else 0

def favorable (u g : BooleanFunction n) (z : Fin m → BitString n) (S : Finset (BitString n))
    (a x : BitString n) := if fixedSum u g z S a < 0 then !(u x) else u x

def complete (u g : BooleanFunction n) (z : Fin m → BitString n)
    (R S : Finset (BitString n)) : BooleanFunction n := fun x =>
  if x ∈ S then g x else
    decide (∃ a ∈ R, ∃ i, shift a (z i) = x ∧ favorable u g z S a (z i) = true)

theorem Packed.completed_at (hp : Packed z R) (u g : BooleanFunction n)
    {a : BitString n} (ha : a ∈ R) (i : Fin m) (hi : shift a (z i) ∉ S) :
    complete u g z R S (shift a (z i)) = favorable u g z S a (z i) := by
  apply Bool.eq_iff_iff.mpr
  rw [complete,ite_eq_right hi,decide_eq_true_eq]
  constructor
  · rintro ⟨b,hb,j,he,hj⟩
    have hba := hp _ hb _ ha _ _ he
    rw [hba] at he hj
    exact (congrArg (favorable u g z S a) ((Rigidity.translate a).injective he)).symm.trans hj
  exact fun h => ⟨a,ha,i,rfl,h⟩

theorem Packed.favorable_score (hp : Packed z R) (u g : BooleanFunction n)
    (S : Finset (BitString n)) (a : BitString n) (ha : a ∈ R) :
    (m:ℝ) + ∑ i, polarity S (shift a (z i)) ≤
      2 * |correlation u z (complete u g z R S) a| := by
  let h := complete u g z R S
  let v := fixedSum u g z S a
  let b : ℝ := m + ∑ i, polarity S (shift a (z i))
  have he : 2 * correlation u z h a = 2*v + (if v < 0 then -1 else 1)*b := by
    have hm : (m:ℝ) = ∑ _ : Fin m, (1:ℝ) := by simp
    change _ = 2*fixedSum u g z S a + _ * ((m:ℝ) + _)
    rw [hm,correlation,fixedSum,← sum_add_distrib,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hs : shift a (z i) ∈ S
    · simp [h,complete,hs,polarity]
    change 2 * (sign _ * sign (complete u g z R S _)) = _
    rw [hp.completed_at u g ha i hs]
    unfold v
    by_cases hv : fixedSum u g z S a < 0 <;>
      simp [hs,favorable,hv,polarity,sign_self,sign_flip] <;> ring
  change b ≤ 2 * |correlation u z h a|
  split at he
  · linarith only [he,‹v < 0›,neg_le_abs (correlation u z h a)]
  · linarith only [he,‹¬ v < 0›,le_abs_self (correlation u z h a)]

theorem complete_high (u g : BooleanFunction n) (z : Fin m → BitString n)
    (hm : 0 < m) (ha : 0 ≤ α) (hs : (#S:ℝ) + α*2^n ≤ 2^n)
    (ht : (m:ℝ)^2 ≤ 2*2^n*α^(2*t)) :
    ∃ f : BooleanFunction n, (∀ x ∈ S, f x = g x) ∧ ¬ (labelled u z).Below f t := by
  obtain ⟨R,hp,hr,hh⟩ := balanced_pack z hm S
  refine ⟨complete u g z R S,fun x hx => by simp [complete,hx],?_⟩
  apply high_of_sum _ _ _ hm ha ht hr
  have hu := sum_le_sum (hp.favorable_score u g S)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^n)
  linarith only [hh,mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 2^n),
    mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ #R*m)]

end Coherent.Binary

end QGCT.Masking
