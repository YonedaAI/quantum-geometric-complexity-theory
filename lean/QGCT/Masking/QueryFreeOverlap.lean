module

public import QGCT.Masking.QueryFreeSplit

/-!
# Overlap with the XOR of two specified translates

For u equal to the XOR of two f-translates, testing c independent
f-translates against their u image has advantage at most (1−2/N)^c.
At each slot, the two specified addresses exchange a row and its
u image, so their contributions cancel whatever the other slots are.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open Noise (combine emptyTable)
open scoped Classical

namespace Coherent.Free

open Cycles (row observed)

variable {n m c k : ℕ} {M : ℝ}

theorem remove_pair (p : BitString n → ℝ) (x y : BitString n)
    (h : x ≠ y) (hp : p x + p y = 0) (hu : ∀ a, p a ≤ M) :
    ∑ a, p a ≤ (2^n-2)*M := by
  have he : (M-p x) + (M-p y) ≤ ∑ a, (M-p a) := by
    rw [← sum_pair h (f := fun a => M-p a)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => sub_nonneg.mpr (hu a)
  rw [sum_sub_distrib,sum_const,card_univ,rows,nsmul_eq_mul] at he
  push_cast at he
  linarith only [he,hp]

theorem row_shift (f : BooleanFunction n) (a : Fin 2 → BitString n) (v w : BooleanFunction n) :
    combine v (combine (translates f (a 1)) w) =
      combine (row f 2 a) (combine v (combine (translates f (a 0)) w)) := by
  funext x
  change (v x ^^ (translates f (a 1) x ^^ w x)) =
    ((translates f (a 0) x ^^ (translates f (a 1) x ^^ false)) ^^
      (v x ^^ (translates f (a 0) x ^^ w x)))
  cases v x <;> cases w x <;> cases translates f (a 0) x <;> cases translates f (a 1) x <;> rfl

theorem sum_cons (p : (Fin (c+1) → BitString n) → ℝ) :
    ∑ a, p a = ∑ x, ∑ b : Fin c → BitString n, p (Fin.cons x b) := by
  let e := Fin.consEquiv (fun _ : Fin (c+1) => BitString n)
  rw [← Equiv.sum_comp e p,Fintype.sum_prod_type]
  rfl

theorem overlap_rel (hn : (2:ℝ) ≤ 2^n) (E : Experiment n k)
    (f : BooleanFunction n) (a : Fin 2 → BitString n) (v : BooleanFunction n) (c : ℕ) :
    ∑ b, contrast E (row f 2 a) (combine v (row f c b)) ≤ (2^n-2)^c := by
  by_cases ha : a 0 = a 1
  · have he (u : BooleanFunction n) : combine (row f 2 a) u = u := by
      funext x
      change ((translates f (a 0) x ^^ (translates f (a 1) x ^^ false)) ^^ u x) = _
      simp [ha]
    simp only [contrast,he,sub_self,sum_const_zero]
    exact pow_nonneg (sub_nonneg.mpr hn) _
  induction c generalizing v with
  | zero =>
    rw [Fintype.sum_unique,pow_zero]
    exact contrast_upper ..
  | succ c ih =>
    let p (x : BitString n) := ∑ b : Fin c → BitString n,
      contrast E (row f 2 a) (combine v (combine (translates f x) (row f c b)))
    have hp : p (a 0) + p (a 1) = 0 := by
      unfold p
      simp_rw [row_shift f a,contrast_flip]
      rw [sum_neg_distrib,add_neg_cancel]
    have hu (x : BitString n) : p x ≤ (2^n-2)^c := by
      have hh (w : BooleanFunction n) : combine v (combine (translates f x) w) =
          combine (combine v (translates f x)) w := by
        funext y
        simp only [combine,Bool.xor_assoc]
      unfold p
      simp_rw [hh]
      exact ih _
    rw [sum_cons,pow_succ']
    simp only [row,Fin.cons_zero,Fin.cons_succ]
    exact remove_pair p _ _ ha hp hu

theorem overlap (hn : (2:ℝ) ≤ 2^n) (E : Experiment n k)
    (f : BooleanFunction n) (a : Fin 2 → BitString n) (c : ℕ) :
    observed E f c - observed (masked E (row f 2 a)) f c ≤ (2^n-2)^c := by
  have he (u : BooleanFunction n) : combine (emptyTable n) u = u := by
    funext x
    simp [combine,emptyTable]
  simpa only [observed,masked_eval,← sum_sub_distrib,contrast,he] using
    overlap_rel hn E f a (emptyTable n) c

end Coherent.Free

end QGCT.Masking
