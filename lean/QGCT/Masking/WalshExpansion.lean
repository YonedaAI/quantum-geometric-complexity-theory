module

public import QGCT.Masking.WalshAnchor

/-!
# Lifting a sampled tensor through the common Walsh support

A spanning list on the support of f determines the linear expansion
of each translated sign column. If g has the same support it obeys
the very same expansion. Multilinearity lifts agreement on the list
to agreement on the entire cube without changing tensor order.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Submodule Rigidity

namespace Positions

variable {n L m k : ℕ} {f g : BooleanFunction n} {z : Fin L → BitString n}

theorem restricted_inversion (f : BooleanFunction n) (a x : BitString n) :
    (2:ℝ)^n * sign (f (shift a x)) =
      ∑ w : spectrum f, ((coeff f w.val : ℝ) * chi w.val a) * row (spectrum f) x w := by
  have he := congrArg (fun u : ℤ => (u:ℝ)) (inversion f (shift a x))
  push_cast at he
  rw [zs_cast] at he
  simp only [row]
  rw [sum_coe_sort (spectrum f) (fun w => ((coeff f w : ℝ) * chi w a) * chi w x)]
  rw [← he]
  have ht : ∑ w ∈ spectrum f, (coeff f w : ℝ) * chi w (shift a x) =
      ∑ w, (coeff f w : ℝ) * chi w (shift a x) := by
    apply sum_subset (subset_univ _)
    intro w _ hw
    simp only [mem_spectrum,ne_eq,not_not] at hw
    simp [hw]
  rw [← ht]
  simp [chi_shift,mul_assoc]

theorem expand_sign {c : Fin L → ℝ} {x : BitString n}
    (hc : ∑ i, c i • row (spectrum f) (z i) = row (spectrum f) x) (a : BitString n) :
    sign (f (shift a x)) = ∑ i, c i * sign (f (shift a (z i))) := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^n ≠ 0)
  rw [restricted_inversion,mul_sum]
  have he (i : Fin L) : (2:ℝ)^n * (c i * sign (f (shift a (z i)))) =
      ∑ w : spectrum f, ((coeff f w.val : ℝ) * chi w.val a) *
        (c i * row (spectrum f) (z i) w) := by
    rw [mul_left_comm,restricted_inversion,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [he]
  rw [sum_comm (s := univ) (t := univ) (f := fun i w =>
    ((coeff f w.val : ℝ) * chi w.val a) * (c i * row (spectrum f) (z i) w))]
  apply sum_congr rfl
  intro w _
  rw [← mul_sum]
  exact congrArg (_ * ·) (by simpa [Finset.sum_apply] using (congrFun hc w).symm)

theorem expand_moment {c : Fin m → Fin L → ℝ} {xs : Fin m → BitString n}
    (hc : ∀ j, ∑ i, c j i • row (spectrum f) (z i) = row (spectrum f) (xs j)) :
    moment f xs = ∑ u : Fin m → Fin L, (∏ j, c j (u j)) * moment f (z ∘ u) := by
  have he (a : BitString n) :
      ∏ j, sign (f (shift a (xs j))) =
        ∑ u : Fin m → Fin L, (∏ j, c j (u j)) * ∏ j, sign (f (shift a (z (u j)))) := by
    have hh := Fintype.prod_sum (fun j i => c j i * sign (f (shift a (z i))))
    simp only [prod_mul_distrib] at hh
    rw [← hh]
    exact prod_congr rfl fun j _ => expand_sign (hc j) a
  simp only [moment,he,mul_sum,Function.comp_apply]
  rw [sum_comm]

theorem extend_moment (hs : spectrum f = spectrum g) (hz : sampled (spectrum f) z =
    rowSpace (spectrum f)) (hm : ∀ u : Fin m → Fin L, moment f (z ∘ u) = moment g (z ∘ u))
    (xs : Fin m → BitString n) : moment f xs = moment g xs := by
  have hh (j : Fin m) : ∃ c : Fin L → ℝ,
      ∑ i, c i • row (spectrum f) (z i) = row (spectrum f) (xs j) := by
    apply (mem_span_range_iff_exists_fun ℝ (v := row (spectrum f) ∘ z)).mp
    change _ ∈ sampled _ _
    rw [hz]
    exact subset_span (Set.mem_range_self _)
  choose c hc using hh
  have hd : ∀ j, ∑ i, c j i • row (spectrum g) (z i) = row (spectrum g) (xs j) := by
    rw [← hs]
    exact hc
  rw [expand_moment hc,expand_moment hd]
  exact sum_congr rfl fun u _ => congrArg (_ * ·) (hm u)

end Positions

end QGCT.Masking
