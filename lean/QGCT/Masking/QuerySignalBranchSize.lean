module

public import QGCT.Masking.QuerySignalBranch

/-!
# A common cancelling coordinate and exact edit counts for a switched table
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

theorem switch_sign (f g : BooleanFunction n) (a : BitString ((n+1)+(p+1)))
    (x : BitString n) (b : Bool) (y : BitString (p+1)) :
    sign (branch (balance f) (balance g) p (shift (Fin.append (push b x) y) a)) =
      sign b * sign (branch (balance f) (balance g) p
        (shift (Fin.append (push false x) y) a)) := by
  obtain ⟨z,u,rfl⟩ : ∃ z u, push z u = y := ⟨_,_,Noise.push_rest y⟩
  have hh (v : BooleanFunction n) (t : BitString (n+1)) :
      sign (balance v (shift (push b x) t)) =
        sign b * sign (balance v (shift (push false x) t)) := by
    simp only [balance,Noise.rest_shift,Noise.rest_push,
      show shift (push b x) t 0 = (t 0 ^^ b) from rfl,
      show shift (push false x) t 0 = (t 0 ^^ false) from rfl,
      Bool.xor_false,Tagged.sign_xor]
    ring
  rw [branch_sign,branch_sign,hh,hh]
  split <;> ring

theorem branch_odd (f g : BooleanFunction n) (hd : Odd d)
    (xs : Fin d → BitString ((n+1)+(p+1))) :
    moment (branch (balance f) (balance g) p) xs = 0 := by
  rw [moment,sum_blocks]
  apply sum_eq_zero
  intro y _
  rw [Tagged.sum_push,sum_comm]
  apply sum_eq_zero
  intro x _
  have hh (b : Bool) :
      (∏ i, sign (branch (balance f) (balance g) p
        (shift (Fin.append (push b x) y) (xs i)))) =
        sign b ^ d * ∏ i, sign (branch (balance f) (balance g) p
          (shift (Fin.append (push false x) y) (xs i))) := by
    conv_lhs =>
      arg 2
      ext i
      rw [switch_sign]
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.sum_bool,hh,hh false]
  simp [sign,hd.neg_one_pow]

theorem edits_sum (f g : BooleanFunction n) :
    Noise.edits f g = ∑ x, if f x = g x then 0 else 1 := by
  have hh : Noise.edits f g = ∑ x, if f x ≠ g x then 1 else 0 := by
    rw [Noise.edits,Finset.sum_boole];simp
  rw [hh]
  exact sum_congr rfl fun x _ => by by_cases he : f x = g x <;> simp [he]

theorem branch_edits (f g u : BooleanFunction n) (p : ℕ) :
    Noise.edits (branch f u p) (branch g u p) = 2 * Noise.edits f g := by
  rw [edits_sum,edits_sum,sum_tags]
  rw [sum_eq_single (origin p)]
  · simp [branch,two_mul]
  · intro y _ hy
    simp [branch,hy]
  simp

theorem balance_edits (f g : BooleanFunction n) :
    Noise.edits (balance f) (balance g) = 2 * Noise.edits f g := by
  rw [edits_sum,edits_sum,Tagged.sum_push]
  simp [balance,two_mul]

theorem suffix_edits (f g : BooleanFunction n) (p : ℕ) :
    Noise.edits (pad p f) (pad p g) = 2^p*Noise.edits f g := by
  rw [edits_sum,edits_sum,sum_blocks]
  simp [pad,BitString]

theorem mask_edits {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : BinaryBasis n K) (i : Fin n) (k : ℕ) (f g : BooleanFunction n) :
    Noise.edits (oddMasked b i k f) (oddMasked b i k g) = 2^(k*n)*Noise.edits f g := by
  rw [edits_sum,edits_sum,sum_blocks]
  simp [oddMasked,show argumentWord k n = back (k*n) n from rfl,BitString,mul_sum]

end Coherent.Quotients.Fusion

end QGCT.Masking
