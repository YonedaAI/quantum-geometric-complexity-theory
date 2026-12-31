module

public import QGCT.Catalog.SATMoves

/-!
# Average quadratic cost on arbitrary subsets of the rejecting diagonal

If a single machine correctly distinguishes 2^h diagonal samples,
its snapshot bit budget times its mean number of input movements
is at least 8 h (h−1). This uses both variable-name blocks.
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

variable [Finite Q] (H : Rejects M p T S R)

theorem height_bound (hh : 2^h ≤ R.card) : h ≤ d := by
  have hb : R.card ≤ 2^d := by simpa [Name] using R.card_le_univ
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans hb)

include H

theorem Rejects.average (hh : 2^h ≤ R.card) :
    R.card * (8 * (h * (h-1))) ≤
      costBits k Q T S * ∑ i : ↥R, moveStepCount M (sample p i.val i.val) T := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have he : 0 < costBits k Q T S := by
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.two_pow_pos h).trans_le hh)
    have hx := two_le_card_canonicalSnapshot (State := Q)
      (runsInSpace_effective M (H.runs _ hi)).2
    by_contra! hn
    change Fintype.card _ < 2^(costBits k Q T S) at hu
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hu
    omega
  have hv := aggregate (height_bound hh)
    (show 2^h ≤ Fintype.card ↥R by simpa using hh) hu he H.injective
  rw [Fintype.card_coe] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => H.moves i)))

theorem Rejects.product (hh : 2^h ≤ R.card) :
    8 * (h * (h-1)) ≤ costBits k Q T S * T := by
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos h).trans_le hh)
  refine (H.average hh).trans ?_
  calc
    _ ≤ costBits k Q T S * ∑ _ : ↥R, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun _ _ => moveStepCount_le _ _ _))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]; ring

theorem Rejects.square (hh : 2^h ≤ R.card) :
    (16*(h-1))^2 ≤ 32 * (costBits k Q T S * T) := by
  calc
    _ = 32 * (8 * ((h-1)*(h-1))) := by ring
    _ ≤ 32 * (8 * (h*(h-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    _ ≤ _ := Nat.mul_le_mul_left _ (H.product hh)

end QGCT.Catalog.Split
