module

public import QGCT.Contextual.Mixing

/-!
# A finite obstruction to additive prices

Twenty-four directions suffice to obtain a strict loss, independent of
the measurement dimension. At the zero direction the hyperplane is the
whole space, so we charge one missing lower bound explicitly.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Module Finset

namespace QGCT.Contextual

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {d : ℕ} (A B : BitString d → End 𝕜 H)
variable [FiniteDimensional 𝕜 H]

theorem mixing_pressure (hA : ∀ a, (A a).IsSymmetricProjection)
    (hB : ∀ b, (B b).IsSymmetricProjection) {L F : ℝ} (hL : 0 ≤ L)
    (ha : ∀ a, tr (A a) ≤ F) (hb : ∀ b, tr (B b) ≤ F)
    (incident : ∀ a b, sign a b = 1 → (2/3:ℝ) * tr (B b) ≤ tr (A a * B b))
    (outside : ∀ a b, sign a b = -1 → tr (A a * B b) ≤ (5/8:ℝ) * tr (B b) + 10*L)
    {r : ℝ} (hr : 0 < r) (hs : r^2 = 2^d) :
    (∑ b, tr (B b)) ≤ 48*r*F + 480*2^d*L := by
  have hu := mixing A B hA hB r
  have h₁ := sum_le_sum (s := univ) fun a _ => ha a
  have h₂ := sum_le_sum (s := univ) fun b _ => hb b
  rw [sum_size] at h₁ h₂
  have hl := sum_le_sum (s := univ) fun b _ => signed_lower A B hB hL incident outside b
  rw [← mul_sum, sum_sub_distrib, ← sum_div, sum_size] at hl
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2^d by positivity)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 2^d by positivity)
  have hl' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*r by positivity)
  rw [hs] at hu
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r*2^d by positivity)
  simp only [← hs] at hl' h₁' h₂' hu ⊢
  linarith only [hl',h₁',h₂',hu]

theorem omit_one {G : BitString d → ℝ} (hn : ∀ b, 0 ≤ G b)
    {F C : ℝ} (hC : 0 ≤ C) (hg : ∀ b, b ≠ blank d → F-C ≤ G b) :
    (2:ℝ)^d*(F-C) - F ≤ ∑ b, G b := by
  have h (b) : F-C ≤ G b + if b = blank d then F else 0 := by
    by_cases he : b = blank d
    · rw [ite_eq_left he]
      linarith only [hn b, hC]
    rw [ite_eq_right he, add_zero]
    exact hg b he
  have hu := sum_le_sum (s := univ) fun b _ => h b
  rw [sum_size, sum_add_distrib] at hu
  simpa using (sub_le_iff_le_add.mpr hu)

abbrev Labels := BitString 24

theorem incidence_test (P Q : Labels → End 𝕜 H)
    (hP : ∀ a, (P a).IsSymmetricProjection) (hQ : ∀ b, (Q b).IsSymmetricProjection)
    {L F r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r)
    (ha : ∀ a, tr (P a) ≤ F) (hb : ∀ b, tr (Q b) ≤ F)
    (hv : ∀ b, b ≠ blank 24 → F-(23*r+L) ≤ tr (Q b))
    (inc : ∀ a b, sign a b = 1 → (2/3:ℝ) * tr (Q b) ≤ tr (P a * Q b))
    (out : ∀ a b, sign a b = -1 → tr (P a * Q b) ≤ (5/8:ℝ) * tr (Q b) + 10*L) :
    2*F ≤ 47*r + 1000*L := by
  have h₁ := mixing_pressure P Q hP hQ hL ha hb inc out
    (by norm_num : (0:ℝ) < 4096) (by norm_num)
  have h₂ := omit_one (G := fun b => tr (Q b)) (fun b => tr_nonneg (hQ b))
    (by positivity : (0:ℝ) ≤ 23*r+L) hv
  linarith only [h₁,h₂,hL,hr]

end QGCT.Contextual
