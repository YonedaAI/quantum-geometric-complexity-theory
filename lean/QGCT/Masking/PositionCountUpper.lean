module

public import QGCT.Masking.PositionCountLower

/-!
# An optimal count using a single unsigned scalar per short subset

For order 2t take every subset of the support of an ordered 2t-tuple.
All queries use distinct positions, at most 2t of them. The canonical
half-order gives cardinality at most 2^O(n²/log n).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter

namespace Positions.Scalar

def shortFamily (n t : ℕ) : Family n :=
  univ.biUnion fun xs : Fin (2*t) → BitString n => (univ.image xs).powerset

theorem short_width {n t : ℕ} {U : Pool n} (hu : U ∈ shortFamily n t) :
    U.card ≤ 2*t := by
  obtain ⟨xs,_,hx⟩ := mem_biUnion.mp hu
  exact (card_le_card (mem_powerset.mp hx)).trans (card_image_le.trans (by simp))

theorem short_count (n t : ℕ) : (shortFamily n t).card ≤ 2^((n+1)*(2*t)) := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : Fin (2*t) → BitString n, 2^(2*t) := sum_le_sum fun xs _ => by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by decide) (card_image_le.trans (by simp))
    _ = _ := by simp [BitString,pow_add,pow_mul,mul_pow]

theorem short_lifts {n t : ℕ} {f g : BooleanFunction n}
    (h : SubsetSame (shortFamily n t) t f g) : EvenAgreement f g t := by
  intro xs
  have he (U : Pool n) (hu : U ⊆ univ.image xs) :
      value (distinct U) t f = value (distinct U) t g :=
    h U (mem_biUnion.mpr ⟨xs,mem_univ _,mem_powerset.mpr hu⟩)
  exact (subset_iff _ _ _ _).mp he xs (fun i => mem_image_of_mem _ (mem_univ i))

theorem short_reconstructs (n : ℕ) :
    SubsetReconstructs (n+2) (halfOrder n) (shortFamily n (halfOrder n)) := by
  intro f g hm H hg
  exact full_majority (short_lifts hm) (resolves n).pos (by omega)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n)).trans (resolves n)) hg

theorem half_digits {n : ℕ} (hn : 0 < n) : halfOrder n ≤ n/digits n+1 := by
  rw [order_iff,Resolves]
  have hh : 2^(digits n) ≤ (n+2)^2 := by
    rw [digits,pow_succ]
    exact (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hn.ne')).trans (by nlinarith)
  apply (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n+1 ≤ digits n * (n/digits n+1) from Nat.lt_mul_div_succ _ (digits_pos n))).trans
  rw [pow_mul,pow_mul (n+2)]
  exact Nat.pow_le_pow_left hh _

theorem count_bits {n : ℕ} (hn : 0 < n) :
    (n+1)*(2*halfOrder n)*digits n ≤ 8*n^2 := by
  have hd : digits n ≤ n := Nat.log_lt_self _ hn.ne'
  have hh : halfOrder n * digits n ≤ 2*n := by
    apply (Nat.mul_le_mul_right _ (half_digits hn)).trans
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self n (digits n)
    omega
  calc
    _ = 2*((n+1)*(halfOrder n*digits n)) := by ring
    _ ≤ 2*((2*n)*(2*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hh)
    _ = _ := by ring

theorem short_count_bound {a : ℕ → ℕ} (ha : CountScale a) :
    CountBound a (fun n => shortFamily n (halfOrder n)) := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨8*C,?_⟩
  filter_upwards [hC,eventually_ge_atTop 1] with n hn h1
  apply (short_count _ _).trans
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_mul_le_mul_right _ (digits_pos n)
  exact (count_bits h1).trans ((Nat.mul_le_mul_left 8 hn).trans (by ring_nf;exact le_rfl))

theorem short_polynomial : PolynomialWidth (fun n => shortFamily n (halfOrder n)) := by
  have hh : PolynomiallyBounded (fun n : ℕ => 2*(n+1)) := by fun_prop
  apply hh.mono_of_le
  intro n
  exact Finset.sup_le fun _ hu => (short_width hu).trans (Nat.mul_le_mul_left _ (order_bound n))

end Positions.Scalar

end QGCT.Masking
