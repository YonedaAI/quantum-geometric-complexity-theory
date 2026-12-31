module

public import QGCT.Masking.NoiseBasis
public import QGCT.Masking.NoiseTruncate

/-!
# Riesz products on independent patterns

The product is nonnegative for a bias in [−1,1]. Independent subset
sums give the exact normalization. Testing against the discrepancy
transform recovers its coefficients at those subset sums.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Noise

variable {X : Type*} [Fintype X] {B : Finset (X → Bool)} {w : (X → Bool) → ℝ} {t : ℝ}

def riesz (B : Finset (X → Bool)) (w : (X → Bool) → ℝ) (t : ℝ) (y : X → Bool) :=
  ∏ u ∈ B, (w u * t * (test u y : ℝ) + 1)

theorem test_abs (u y : X → Bool) : |(test u y : ℝ)| = 1 := by
  have hh := Int.cast_inj (α := ℝ) |>.mpr (test_sq u y)
  push_cast at hh
  rcases sq_eq_one_iff.mp (show (test u y : ℝ)^2 = 1 from by rw [sq,hh]) with h|h <;>
    simp [h]

theorem riesz_nonneg (hw : ∀ u, |w u| = 1) (ht : |t| ≤ 1) (y : X → Bool) :
    0 ≤ riesz B w t y := by
  apply prod_nonneg
  intro u _
  have hh : |w u * t * (test u y : ℝ)| ≤ 1 := by
    simpa only [abs_mul,hw,test_abs,mul_one,one_mul] using ht
  linarith only [(abs_le.mp hh).1]

variable [DecidableEq X]

theorem riesz_expand (B : Finset (X → Bool)) (w : (X → Bool) → ℝ) (t : ℝ)
    (F : (X → Bool) → ℝ) :
    ∑ y, riesz B w t y * F y =
      ∑ A ∈ B.powerset, ((∏ u ∈ A, w u) * t^#A) *
        ∑ y, (test (rowSum A) y : ℝ) * F y := by
  have he (y : X → Bool) : riesz B w t y =
      ∑ A ∈ B.powerset, ((∏ u ∈ A, w u) * t^#A) * (test (rowSum A) y : ℝ) := by
    simp only [riesz,prod_add_one,prod_mul_distrib,prod_const,test_rowSum,Int.cast_prod]
  simp only [he,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem test_mean (u : X → Bool) :
    ∑ y, (test u y : ℝ) = if u = (fun _ => false) then (2:ℝ)^Fintype.card X else 0 := by
  have hh := congrArg (fun a : ℤ => (a:ℝ)) (orthogonal u (fun _ => false))
  simpa [test] using hh

theorem riesz_mass (hi : Set.InjOn (rowSum (X := X)) ↑B.powerset)
    (w : (X → Bool) → ℝ) (t : ℝ) :
    ∑ y, riesz B w t y = (2:ℝ)^Fintype.card X := by
  have h0 : rowSum (∅ : Finset (X → Bool)) = (fun _ => false) := by funext; simp [rowSum]
  have he := riesz_expand B w t (fun _ => 1)
  simp only [mul_one,test_mean] at he
  rw [he,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)) ?_]
  · simp [h0]
  intro A ha hn
  have hh : rowSum A ≠ (fun _ => false) := by
    intro h
    apply hn
    apply hi ha (mem_powerset.mpr (empty_subset _))
    rw [h0,h]
  simp [hh]

variable {I : Type*} [Fintype I]

theorem invert (R P : I → X → Bool) (S : Finset X) (v : X → Bool) :
    ∑ y, (test v y : ℝ) * bias R P S y =
      (2:ℝ)^Fintype.card X * mass R P S v := by
  have he (u : X → Bool) :
      ∑ y, test v y * (mass R P S u * test u y) =
        mass R P S u * (if v = u then (2:ℤ)^Fintype.card X else 0) := by
    rw [← orthogonal,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hh : ∑ y, test v y * bias R P S y = (2:ℤ)^Fintype.card X * mass R P S v := by
    simp only [bias,mul_sum]
    rw [sum_comm]
    simp only [he,mul_ite,mul_zero,sum_ite_eq]
    by_cases h : v ∈ supp R P S
    · rw [ite_eq_left h,mul_comm]
    rw [ite_eq_right h]
    rw [mem_supp,not_not] at h
    rw [h,mul_zero]
  exact_mod_cast hh

theorem riesz_mean (R P : I → X → Bool) (S : Finset X) (B : Finset (X → Bool))
    (w : (X → Bool) → ℝ) (t : ℝ) :
    ∑ y, riesz B w t y * bias R P S y = (2:ℝ)^Fintype.card X *
      ∑ A ∈ B.powerset, (∏ u ∈ A, w u) * (mass R P S (rowSum A) : ℝ) * t^#A := by
  rw [riesz_expand,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [invert]
  ring

variable {R P : I → X → Bool} {S : Finset X} {E : ℝ}

theorem riesz_bound (hi : Set.InjOn (rowSum (X := X)) ↑B.powerset)
    (hw : ∀ u, |w u| = 1) (ht : |t| ≤ 1)
    (h : ∀ y, |(bias R P S y : ℝ)| ≤ E) :
    |∑ A ∈ B.powerset, (∏ u ∈ A, w u) * (mass R P S (rowSum A) : ℝ) * t^#A| ≤ E := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^Fintype.card X)
  have hh := riesz_nonneg (B := B) hw ht
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^Fintype.card X),← abs_mul,← riesz_mean,
    abs_of_pos (by positivity : (0:ℝ) < 2^Fintype.card X),← riesz_mass hi w t,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro y _
  rw [abs_mul,abs_of_nonneg (hh y)]
  exact mul_le_mul_of_nonneg_left (h y) (hh y)

end Noise

end QGCT.Masking
