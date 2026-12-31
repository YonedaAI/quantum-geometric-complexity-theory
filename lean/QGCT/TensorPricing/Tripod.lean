module

public import QGCT.TensorPricing.WebRound

/-!
# Distance coordinates for three terminals

For distances d(i,j) = aᵢ + aⱼ, assign to a point x the three
coordinates d(i,x) - aᵢ. At most one is negative. A uniform lower
bound of 3u on their sum is exactly a gap in the three-site median
problem. We reserve the positive parts up to u for rounding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset

namespace QGCT.TensorPricing.Rounding

structure Admissible (u : ℝ) (x : Signal) : Prop where
  pair : ∀ i j, i ≠ j → 0 ≤ x i + x j
  excess : 3*u ≤ ∑ i, x i

def clamp (u t : ℝ) := min (max t 0) u
def border (u : ℝ) (x : Signal) : Signal := fun i => clamp u (x i)
def arm (x : Signal) : Signal := fun i => max (-x i) 0
def outer (u : ℝ) (x : Signal) : Signal := fun i => max (arm x i-u) 0
def span (x y : Signal) := ∑ i, |x i-y i|

def Estimate (u : ℝ) (x y : Signal) (d : ℝ) : Prop :=
  penalty (border u x) (border u y) + span (outer u x) (outer u y) +
    3 * span (arm x) (arm y) ≤ 4*d

variable {u d : ℝ} {x y : Signal}

theorem estimate_swap (he : Estimate u x y d) : Estimate u y x d := by
  have h (x y : Signal) : span x y = span y x :=
    sum_congr rfl fun _ _ => abs_sub_comm _ _
  have h' (x y : Signal) : penalty x y = penalty y x :=
    congrArg₂ (· + ·) (h x y) (abs_sub_comm _ _)
  unfold Estimate
  rw [h', h, h (arm y)]
  exact he

theorem clamp_nonneg (hu : 0 ≤ u) (t : ℝ) : 0 ≤ clamp u t :=
  le_min (le_max_right _ _) hu

theorem clamp_lip (u a b : ℝ) : |clamp u a - clamp u b| ≤ |a-b| :=
  (abs_min_sub_min_le_max _ _ _ _).trans
    (max_le (abs_max_sub_max_le_abs _ _ _) (by simp))

theorem clamp_zero (hu : 0 ≤ u) {t : ℝ} (ht : t ≤ 0) : clamp u t = 0 :=
  by rw [clamp,max_eq_right ht,min_eq_left hu]

theorem clamp_full {t : ℝ} (ht : u ≤ t) : clamp u t = u :=
  min_eq_right (ht.trans (le_max_left _ _))

theorem clamp_range (hu : 0 ≤ u) (a b : ℝ) : |clamp u a - clamp u b| ≤ u := by
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ (clamp_nonneg hu b)).trans (min_le_right _ _),
    (sub_le_self _ (clamp_nonneg hu a)).trans (min_le_right _ _)⟩

theorem clamp_cap {a t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha : a ≤ t+s) : clamp u a ≤ min t u + s := by
  rcases le_total t u with he|he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans (max_le ha (add_nonneg ht hs))
  · rw [min_eq_right he]
    exact le_trans (min_le_right _ _) (le_add_of_nonneg_right hs)

theorem residual_bound {a b m t l : ℝ} (ht : 0 ≤ t) (hm : t ≤ m)
    (hl : 0 ≤ l) (ha : m ≤ a) (hb : t ≤ b) (hd : |a-b| ≤ m-t+l) :
    |clamp u a - clamp u b| ≤ min m u - min t u + l := by
  rcases le_total m u with he|he
  · rw [min_eq_left he, min_eq_left (hm.trans he)]
    exact (clamp_lip u _ _).trans hd
  · rw [min_eq_right he, clamp_full (he.trans ha), clamp, max_eq_left (ht.trans hb),
      abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    have h' := min_le_min_right u hb
    linarith

theorem decompose (u t : ℝ) : min t u + max (t-u) 0 = t := by
  rcases le_total t u with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),add_zero]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring

theorem low_arm (hu : 0 ≤ u) {i : Fin 3} (hx : x i ≤ 0) :
    low (border u x) = 0 := by
  apply le_antisymm _ (low_nonneg (fun _ => clamp_nonneg hu _))
  exact (low_le _ i).trans_eq (clamp_zero hu hx)

theorem sum3 (f : Signal) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

theorem other (i : Fin 3) : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  fin_cases i <;> decide

theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide

theorem zero_arm (x : Signal) {i : Fin 3} (hi : 0 ≤ x i) : arm x i = 0 :=
  max_eq_right (neg_nonpos.mpr hi)

theorem zero_outer (hu : 0 ≤ u) (x : Signal) {i : Fin 3} (hi : 0 ≤ x i) : outer u x i = 0 := by
  rw [outer,zero_arm _ hi,max_eq_right (sub_nonpos.mpr hu)]

theorem estimate_centre (hu : 0 ≤ u) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hd : ∀ i, |x i-y i| ≤ d) : Estimate u x y d := by
  have h (i : Fin 3) : |border u x i - border u y i| ≤ d := (clamp_lip u _ _).trans (hd i)
  have h₁ := sum_le_sum (s := univ) (fun i _ => h i)
  have h₂ := low_lip h
  simp only [Estimate,penalty,span,zero_arm _ (hx _),zero_arm _ (hy _),
    zero_outer hu _ (hx _),zero_outer hu _ (hy _),sub_self,abs_zero,sum_const_zero, add_zero,
    mul_zero]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h₁
  linarith

end QGCT.TensorPricing.Rounding
