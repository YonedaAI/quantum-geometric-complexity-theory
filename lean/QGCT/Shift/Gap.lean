module

public import QGCT.Shift.Incidence

/-!
# Rejection is a one-dimensional isolated ground space
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

open Matrix
open scoped ComplexOrder

variable {m : ℕ} {v : Cell m → ℂ} {f : Cell m → Bool}

theorem mass_pos (hv : v ≠ 0) : 0 < mass v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨x,mem_univ _,pow_pos (norm_pos_iff.mpr hx) _⟩

theorem norm_dot (v : Cell m → ℂ) : star v ⬝ᵥ v = (mass v : ℂ) := by
  rw [mass,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => conj_product _

theorem loss_nonneg (f : Cell m → Bool) (v : Cell m → ℂ) : 0 ≤ loss f v :=
  sum_nonneg fun _ _ => by split <;> simp

theorem marked {a : Cell m} (ha : f a = true) (v : Cell m → ℂ) :
    mass v ≤ 7 * 2^m * form f v := by
  have he : ‖v a‖^2 ≤ loss f v := by
    unfold loss
    simpa only [ha,ite_true] using single_le_sum
      (f := fun x => if f x then ‖v x‖^2 else 0)
      (fun _ _ => by split <;> simp) (mem_univ a)
  exact (point v a).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity))

theorem bounded (f : Cell m → Bool) (v : Cell m → ℂ) : form f v ≤ 9 * mass v := by
  have hl : loss f v ≤ mass v := sum_le_sum (fun x _ => by split <;> simp)
  unfold form
  linarith only [hl,energy_le v]

theorem mean_zero (hv : ∑ x, v x = 0) :
    mass v ≤ 6 * 2^m * energy v := by
  let a : Cell m := fun _ => false
  have he (x : Cell m) :
      ‖v x - v a‖^2 = ‖v x‖^2 + ‖v a‖^2 - 2 * (v x * star (v a)).re := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.star_def]
  apply le_trans _ (anchored v a)
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,← sum_mul,hv]
  simp only [zero_mul,Complex.zero_re,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem unmarked (hf : ∀ a, f a = false) (c : ℂ) :
    H f *ᵥ (fun _ => c) = 0 := by
  ext x
  simp [local_action,hf]

theorem sum_unmarked (hf : ∀ a, f a = false) (v : Cell m → ℂ) : ∑ x, (H f *ᵥ v) x = 0 := by
  have ht : star (fun _ : Cell m => (1:ℂ)) ⬝ᵥ (H f *ᵥ v) = 0 := by
    rw [dotProduct_mulVec,← (positive f).isHermitian.eq,← star_mulVec,
      unmarked hf,star_zero,zero_dotProduct]
  simpa [dotProduct] using ht

theorem ground (he : H f *ᵥ v = 0) (a y : Cell m) : v y = v a := by
  have hh := quadratic f v
  rw [he,dotProduct_zero,eq_comm,Complex.ofReal_eq_zero] at hh
  have hz : energy v = 0 := by
    unfold form at hh
    linarith only [energy_nonneg v,loss_nonneg f v,hh]
  have h := (single_le_sum (f := fun x => ‖v x - v a‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ y)).trans (anchored v a)
  rw [hz,mul_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))

theorem small {l : ℝ} (hl : 7 * 2^m * l < 1) (hv : v ≠ 0)
    (he : H f *ᵥ v = (l:ℂ) • v) :
    (∀ a, f a = false) ∧ l = 0 ∧ ∀ a y, v y = v a := by
  have hm := mass_pos hv
  have hq : form f v = l * mass v := by
    apply Complex.ofReal_inj.mp
    rw [← quadratic,he,dotProduct_smul,norm_dot,smul_eq_mul,Complex.ofReal_mul]
  have hs : 7 * 2^m * form f v < mass v := by
    rw [hq,← mul_assoc]
    exact mul_lt_of_lt_one_left hm hl
  have hf (x) : f x = false := Bool.eq_false_iff.mpr fun hx => hs.not_ge (marked hx v)
  have hz : l = 0 := by
    by_contra hn
    have ht := sum_unmarked hf v
    rw [he] at ht
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at ht
    have hy := mean_zero ((mul_eq_zero.mp ht).resolve_left (by exact_mod_cast hn))
    unfold form at hs
    nlinarith only [hy,hs,mul_nonneg (show (0:ℝ) ≤ 2^m by positivity) (energy_nonneg v),
      mul_nonneg (show (0:ℝ) ≤ 2^m by positivity) (loss_nonneg f v)]
  rw [hz,Complex.ofReal_zero,zero_smul] at he
  exact ⟨hf,hz,ground he⟩

end QGCT.Shift
