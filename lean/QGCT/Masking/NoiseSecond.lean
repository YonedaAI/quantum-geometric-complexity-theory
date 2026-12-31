module

public import QGCT.Masking.NoiseSurvival

/-!
# Second moments at the unit sign-error threshold

If every product of at most k translates of a sign has nonnegative
sum, its average is controlled from below by the diagonal terms of
the second moment. Even powers make all other terms nonnegative.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Noise

variable {n k m : ℕ} {s : BitString n → ℤ}

theorem experiment_square (s : BitString n → ℤ) (k : ℕ) :
    ∑ xs : Fin k → BitString n, (∑ a, experiment s xs a)^2 =
      ∑ a, ∑ b, (∑ x, s (shift a x) * s (shift b x))^k := by
  have he (a b) :
      ∑ xs : Fin k → BitString n, experiment s xs a * experiment s xs b =
        (∑ x, s (shift a x) * s (shift b x))^k := by
    simp only [experiment,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin k) x => s (shift a x) * s (shift b x))]
    simp
  simp only [sq (∑ _, _),sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  exact sum_congr rfl (fun b _ => he a b)

theorem experiment_survival (hs : ∀ x, s x * s x = 1) (hk : Even k)
    (hn : ∀ xs : Fin k → BitString n, 0 ≤ ∑ a, experiment s xs a) :
    ((2:ℤ)^n)^k ≤ ∑ xs : Fin k → BitString n, ∑ a, experiment s xs a := by
  have he : (2:ℤ)^n * ((2:ℤ)^n)^k ≤
      ∑ xs : Fin k → BitString n, (∑ a, experiment s xs a)^2 := by
    rw [experiment_square]
    apply le_trans (le_of_eq (show (2:ℤ)^n * ((2:ℤ)^n)^k =
        ∑ _ : BitString n, ((2:ℤ)^n)^k by simp [BitString]))
    apply sum_le_sum
    intro a _
    have ht : ((2:ℤ)^n)^k = (∑ x, s (shift a x) * s (shift a x))^k := by
      simp [hs,BitString]
    rw [ht]
    exact single_le_sum (f := fun b => (∑ x, s (shift a x) * s (shift b x))^k)
      (fun _ _ => hk.pow_nonneg _) (mem_univ _)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℤ) < 2^n)
  apply he.trans
  rw [mul_sum]
  apply sum_le_sum
  intro xs _
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (hn xs)
  simpa using sum_penalty (experiment_sq hs xs) ∅ (by simp)

theorem sign_survival (hs : ∀ x, s x * s x = 1)
    (he : ∑ x, s x = (2:ℤ)^n - 2*m) (hm : m ≤ 2^n)
    (hn : ∀ t ≤ k, ∀ xs : Fin t → BitString n, 0 ≤ ∑ a, experiment s xs a) :
    k * m ≤ 2 * (n+1) * 2^n := by
  by_cases hk : k ≤ 1
  · exact (Nat.mul_le_mul hk hm).trans (by rw [one_mul];exact Nat.le_mul_of_pos_left _ (by positivity))
  have ht := hn 1 (by omega) ![origin n]
  simp [experiment,he] at ht
  have hh : 2*m ≤ 2^n := by
    have hp : 2*(m:ℤ) ≤ 2^n := by omega
    exact_mod_cast hp
  have h₁ : 2*(k/2) ≤ k := Nat.mul_div_le _ _
  have hu := survival_count s (2*m) hh (by push_cast;exact he)
    (experiment_survival hs (even_two_mul (k/2)) (hn _ h₁))
  apply le_trans _ hu
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right m (by omega)

end Noise

end QGCT.Masking
