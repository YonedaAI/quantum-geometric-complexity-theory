module

public import QGCT.Masking.QueryPromiseUpper
public import QGCT.Masking.QueryBitSparse

/-!
# A sparse target makes the promise cost exponential

Every successful experiment distinguishes all translations of the
sparse target from the zero table. This forces a square-root lower
bound up to the square root of the support size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Batch QGCT.Voting Noise Cslib.Circuits
open scoped Classical

namespace Coherent.Binary

variable {n m t q s : ℕ} {u : BooleanFunction n} {z : Fin m → BitString n}
    {E : Experiment n q}

theorem promise_bias {δ : ℝ} (hi : ∀ a, δ ≤ E.accept (emptyTable n) - E.accept (translates u a)) :
    δ * 2^n ≤ 4*(q:ℝ)^2 * edits u (emptyTable n) := by
  have hu := sparse_bound u E.x E.unit E.U E.A E.symm E.effect q
  change |(∑ a, E.accept (translates u a)) - (∑ _ : BitString n, E.accept (emptyTable n))| ≤ _ at hu
  rw [abs_sub_comm,← sum_sub_distrib] at hu
  have hl := sum_le_sum (s := univ) (fun a _ => hi a)
  rw [sum_const,card_univ,rows,nsmul_eq_mul] at hl
  push_cast at hl
  rw [mul_comm δ]
  exact hl.trans ((le_abs_self _).trans hu)

theorem promise_lower (hs : ∀ x ∉ univ.image z, u x = false)
    (h₀ : (labelled u z).Below (emptyTable n) t)
    (h : Promise u (labelled u z) t E) : 3*2^n ≤ 16*q^2*m := by
  have he : edits u (emptyTable n) ≤ m := by
    apply le_trans _ (show #(univ.image z) ≤ m from card_image_le.trans (by simp))
    apply card_le_card
    intro x hx
    by_contra hn
    exact (mem_filter.mp hx).2 (hs x hn)
  have hp := promise_bias (u := u) (δ := 3/4) (E := E) (fun a => by
    rw [h.1,sub_zero]
    exact h.2 _ h₀ a)
  have hh := hp.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity))
  exact_mod_cast (show (3:ℝ)*2^n ≤ 16*q^2*m by linarith only [hh])

theorem empty_cheap (hs : 1 ≤ s) : Cheap s (emptyTable n) := by
  have hc : size (emptyTable n) ≤ 1 := (Synthesis.const (s := inputs n) false).complexity_le
  exact (maximum_complexity _).trans (Nat.cast_le.mpr (hc.trans hs))

end Coherent.Binary

end QGCT.Masking
