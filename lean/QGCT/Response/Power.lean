module

public import QGCT.Response.Window

/-!
# A finite angular power estimate with absolute error eight
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset intervalIntegral
open scoped ComplexConjugate

namespace QGCT.Response

def mass (s : Finset ℕ) (a : ℕ → ℂ) : ℝ := ∑ i ∈ s, ‖a i‖^2

variable {a : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (h : ℝ)

include ha in
theorem entry_error (i j : ℕ) :
    ‖a i * conj (a j) * kernel h (difference i j)^2 -
      (if i = j then ((‖a i‖^2:ℝ):ℂ)*(h:ℂ)^2 else 0)‖ ≤ upper i j + upper j i := by
  by_cases he : i = j
  · subst j
    simp [difference,upper,Complex.mul_conj,Complex.sq_norm]
  have hn : difference i j ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (increasing.injective.ne he))
  rw [ite_eq_right he,sub_zero,norm_mul,norm_mul,RCLike.norm_conj,norm_pow]
  refine le_trans ?_ (two_sided he)
  calc
    _ ≤ 1 * 1 * (2 / |difference i j|)^2 :=
      mul_le_mul (mul_le_mul (ha i) (ha j) (norm_nonneg _) (by norm_num))
        (pow_le_pow_left₀ (norm_nonneg _) (kernel_bound h hn) 2) (by positivity) (by norm_num)
    _ = _ := by rw [one_mul,one_mul]; rfl

include ha in
theorem power (s : Finset ℕ) :
    ‖window s a h - ((mass s a:ℂ)*(h:ℂ)^2)‖ ≤ 8 := by
  have hd : (mass s a:ℂ) * (h:ℂ)^2 =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then ((‖a i‖^2:ℝ):ℂ)*(h:ℂ)^2 else 0 := by
    rw [mass,Complex.ofReal_sum,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  rw [integrated,hd,← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum fun i _ => ?_) (total s))
  rw [← sum_sub_distrib]
  exact le_trans (norm_sum_le _ _) (sum_le_sum fun j _ => entry_error ha h i j)

theorem window_bound (s : Finset ℕ) {h B : ℝ} (hh : 0 ≤ h)
    (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖pulse s a t‖ ≤ B) :
    ‖window s a h‖ ≤ B^2*h^2 := by
  have hc (x : ℝ) (hx : x ∈ Set.uIoc 0 h) :
      ‖∫ y in (0:ℝ)..h, ((‖pulse s a (x+y)‖^2:ℝ):ℂ)‖ ≤ B^2*h := by
    rw [Set.uIoc_of_le hh] at hx
    have he (y : ℝ) (hy : y ∈ Set.uIoc 0 h) :
        ‖((‖pulse s a (x+y)‖^2:ℝ):ℂ)‖ ≤ B^2 := by
      rw [Set.uIoc_of_le hh] at hy
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hm : x+y ∈ Set.Icc 0 (2*h) :=
        ⟨add_nonneg hx.1.le hy.1.le,by linarith only [hx.2,hy.2]⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (hb _ hm) _
    simpa [abs_of_nonneg hh] using norm_integral_le_of_norm_le_const he
  simpa [window,abs_of_nonneg hh,mul_assoc,← sq] using norm_integral_le_of_norm_le_const hc

include ha in
theorem sector_bound (s : Finset ℕ) {h B : ℝ} (hh : 0 ≤ h)
    (hb : ∀ t ∈ Set.Icc 0 (2*h), ‖pulse s a t‖ ≤ B) :
    mass s a * h^2 ≤ B^2*h^2 + 8 := by
  have he := norm_sub_norm_le ((mass s a:ℂ)*(h:ℂ)^2) (window s a h)
  have hm : 0 ≤ mass s a := sum_nonneg fun _ _ => sq_nonneg _
  have hc : ‖(mass s a:ℂ)*(h:ℂ)^2‖ = mass s a * h^2 := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm]
  rw [hc,norm_sub_rev _ (window s a h)] at he
  linarith only [he,window_bound s hh hb,power ha h s]

end QGCT.Response
