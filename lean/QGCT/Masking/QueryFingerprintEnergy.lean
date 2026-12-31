module

public import QGCT.Masking.QueryFingerprint

/-!
# Mean squared overlap of a table fingerprint

Distinct marked characters are orthogonal as functions of the table.
A fixed test vector captures at most the reciprocal number of marks
in mean squared overlap when the vector has norm one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Langlands.Arithmetic
open scoped ComplexConjugate Classical

namespace Coherent.Fingerprint

variable {n : ℕ} {J : Type} [Fintype J] {S : J → Finset (BitString n)}

theorem orthogonal_of_missing {U V : Finset (BitString n)} (h : ¬ U ⊆ V) :
    ∑ f, character f U * character f V = 0 := by
  obtain ⟨x,hx,hy⟩ := not_subset.mp h
  have he (f : BooleanFunction n) : character (swapAt x f) V = character f V :=
    prod_congr rfl fun y h => by
      rw [swapAt,ite_eq_right (show y ≠ x from fun he => hy (he ▸ h))]
  have hi : ∑ f, character f U * character f V = -∑ f, character f U * character f V := by
    rw [← sum_neg_distrib]
    apply Fintype.sum_equiv ((swapAt_inv x).toPerm _)
    intro f
    change _ = -(character (swapAt x f) U * character (swapAt x f) V)
    rw [he,show character (swapAt x f) U = -character f U from swapAt_walsh f hx,
      neg_mul,neg_neg]
  linear_combination (norm := ring) hi / 2

omit [Fintype J] in
theorem orthogonal (hs : Function.Injective S) (j k : J) :
    ∑ f, character f (S j) * character f (S k) =
      if j = k then (Fintype.card (BooleanFunction n) : ℂ) else 0 := by
  by_cases h : j = k
  · subst k
    simp only [character,← sq,walsh_sq,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [ite_eq_right h]
  by_cases he : S j ⊆ S k
  · simp_rw [mul_comm (character _ (S j))]
    exact orthogonal_of_missing (fun h' => h (hs (Subset.antisymm he h')))
  exact orthogonal_of_missing he

theorem real_character (f : BooleanFunction n) (U : Finset (BitString n)) :
    conj (character f U) = character f U := by
  rcases sq_eq_one_iff.mp (walsh_sq f U) with h|h <;> simp [character,h]

theorem parseval (hs : Function.Injective S) (v : J → ℂ) :
    ∑ f, ‖∑ j, v j * character f (S j)‖ ^ 2 =
      Fintype.card (BooleanFunction n) * ∑ j, ‖v j‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm,Complex.ofReal_sum,Complex.ofReal_mul,← Complex.mul_conj,
    Complex.ofReal_natCast,map_sum,map_mul,real_character]
  have he (f : BooleanFunction n) :
      (∑ j, v j * character f (S j)) * (∑ k, conj (v k) * character f (S k)) =
      ∑ j, ∑ k, (v j * conj (v k)) * (character f (S j) * character f (S k)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp [← mul_sum,orthogonal hs,mul_comm]

theorem overlap [Nonempty J] (hs : Function.Injective S) (x : Space n (Bool × J)) :
    Fintype.card J * (∑ f, ‖inner ℂ x (state S f)‖ ^ 2) ≤
      Fintype.card (BooleanFunction n) * ‖x‖ ^ 2 := by
  let v (j : J) := inner ℂ (fiber x j) (rest n)
  have he (f : BooleanFunction n) : inner ℂ x (state S f) =
      (normal J:ℂ) * ∑ j, v j * character f (S j) := by
    change inner ℂ (pack (fiber x)) _ = _
    rw [state,pack_inner,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [inner_smul_right,inner_smul_right,mul_comm (character _ _)]
  simp only [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum,
    parseval hs]
  rw [← mul_assoc,normal_sq,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← pack_fiber x,pack_norm]
  apply sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_inner_le_norm _ _).trans (by rw [rest_norm,mul_one])

end Coherent.Fingerprint

end QGCT.Masking
