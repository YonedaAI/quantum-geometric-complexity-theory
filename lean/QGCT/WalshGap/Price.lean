module

public import QGCT.WalshGap.Profiles

/-!
# The cost of a profile outside the attainable Euclidean ball
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Finset Matrix Cslib QGCT.Walsh

namespace QGCT.WalshGap

variable {ι : Type} [Fintype ι] {N B t k g : ℝ}

lemma triangle (u v : ι → ℝ) :
    Real.sqrt (∑ i, (v i)^2) ≤ Real.sqrt (∑ i, (u i)^2) +
      Real.sqrt (∑ i, (u i - v i)^2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ u (fun i => v i - u i)
  have he : (∑ i, (v i - u i)^2) = ∑ i, (u i - v i)^2 :=
    sum_congr rfl (fun _ _ => by ring)
  have ht : (∑ i, (v i)^2) = (∑ i, (u i)^2) + (∑ i, (v i-u i)^2)
      + 2*(∑ i, u i * (v i-u i)) := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [← he]
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [add_sq,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [ht,h]

def penalty (N k B t : ℝ) :=
  (max 0 (t * Real.sqrt (k^2 + 1/N^2) - B * Real.sqrt N))^2

theorem outside (u v : ι → ℝ) (hn : 0 < N) (hb : 0 ≤ B)
    (hp : ∑ i, (u i)^2 ≤ B^2)
    (hd : ∑ i, (u i - v i)^2 ≤ g / N)
    (hl : t^2 * (k^2 / N + 1/N^3) ≤ ∑ i, (v i)^2) :
    penalty N k B t ≤ g := by
  have hd' := (le_div_iff₀ hn).mp hd
  have hg : 0 ≤ g := (show 0 ≤ (∑ i, (u i - v i)^2)*N by positivity).trans hd'
  have h₁ := (Real.sqrt_le_iff.mpr ⟨hb,hp⟩)
  have h₂ := Real.sqrt_le_sqrt hd'
  rw [Real.sqrt_mul (by positivity)] at h₂
  have h₃ : t * Real.sqrt (k^2 + 1/N^2) ≤ Real.sqrt (∑ i, (v i)^2) * Real.sqrt N := by
    have hm : (t * Real.sqrt (k^2 + 1/N^2))^2 ≤ (∑ i, (v i)^2)*N := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (show t^2*(k^2 + 1/N^2) = (t^2*(k^2 / N + 1/N^3))*N by field_simp).trans_le
        (mul_le_mul_of_nonneg_right hl hn.le)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hm
  have h₄ := mul_le_mul_of_nonneg_right (triangle u v) (Real.sqrt_nonneg N)
  rw [add_mul] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg N)
  have h₆ : max 0 (t * Real.sqrt (k^2 + 1/N^2) - B * Real.sqrt N) ≤ Real.sqrt g :=
    max_le (Real.sqrt_nonneg _) (by linarith only [h₂,h₃,h₄,h₅])
  exact (pow_le_pow_left₀ (le_max_left _ _) h₆ 2).trans_eq (Real.sq_sqrt hg)

theorem penalty_le (hn : 1 ≤ N) (hk : 0 ≤ k) (ht : 0 ≤ t)
    (h : t*k ≤ B*Real.sqrt N) : penalty N k B t ≤ N * t^2 := by
  have hh : 0 < N := by linarith
  have hi : 1/N^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hn)
  have hs : Real.sqrt (k^2+1/N^2) ≤ k+1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₂ : max 0 (t * Real.sqrt (k^2 + 1/N^2) - B * Real.sqrt N) ≤ t :=
    max_le ht (by linarith only [h,mul_le_mul_of_nonneg_left hs ht])
  exact (pow_le_pow_left₀ (le_max_left _ _) h₂ 2).trans (le_mul_of_one_le_left (by positivity) hn)

end QGCT.WalshGap
