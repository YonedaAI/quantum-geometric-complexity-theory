module

public import QGCT.TensorPricing.Tripod

/-!
# Edges on a common arm or ending in the central region

At a point with negative i-th distance coordinate, the other two
coordinates are bounded below by its depth. If an edge uses nearly
all its length moving along this arm, at most one of the other two
clipped coordinates can change.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace QGCT.TensorPricing.Rounding

variable {u d : ℝ} {x y : Signal} {i j k : Fin 3}

theorem Admissible.off_arm (hx : Admissible u x) (hn : x i ≤ 0) (hij : i ≠ j) :
    0 ≤ x j := by linarith [hx.pair i j hij]

theorem sorted_arm (hu : 0 ≤ u) (hx : Admissible u x) (hy : Admissible u y)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : x i ≤ 0) (hxy : x i ≤ y i) (hyj : 0 ≤ y j) (hyk : 0 ≤ y k)
    (hd : ∀ a, |x a-y a| ≤ d) :
    |border u x j - border u y j| + |border u x k - border u y k| ≤
      min (arm x i) u - min (arm y i) u + 2*(d - (arm x i-arm y i)) := by
  let s := arm x i
  let t := arm y i
  let L := d-(s-t)
  have hs : s = -x i := max_eq_left (neg_nonneg.mpr hi)
  have ht : 0 ≤ t := le_max_right _ _
  have ht' : t ≤ s := max_le_max (neg_le_neg hxy) le_rfl
  have hl : 0 ≤ L := sub_nonneg.mpr (by
    have h : -y i ≤ t := le_max_left _ _
    rw [hs]
    linarith [(abs_sub_le_iff.mp (hd i)).2])
  have aux (a : Fin 3) (ha : i ≠ a) (ha' : 0 ≤ y a) :
      |border u x a - border u y a| ≤ min s u - min t u + L := by
    have hf : s ≤ x a := by rw [hs]; linarith [hx.pair i a ha]
    have hg : t ≤ y a := max_le (by linarith [hy.pair i a ha]) ha'
    apply residual_bound ht ht' hl hf hg
    unfold L
    linarith [hd a]
  change _ ≤ min s u - min t u + 2*L
  rcases le_total u L with h|h
  · have h' := min_le_min_right u ht'
    unfold border
    linarith only [h', h, clamp_range hu (x j) (y j), clamp_range hu (x k) (y k)]
  have hex : (u ≤ x j ∧ u ≤ y j) ∨ (u ≤ x k ∧ u ≤ y k) := by
    have hX := hx.excess
    have hY := hy.excess
    rw [sum3 _ hij hik hjk] at hX hY
    have hI : y i ≤ L := by
      by_cases he : 0 ≤ y i
      · have ht₀ : t = 0 := zero_arm y he
        unfold L
        rw [ht₀,hs]
        linarith [(abs_sub_le_iff.mp (hd i)).2]
      exact le_trans (le_of_not_ge he) hl
    have hD : x i + d ≤ L := by unfold L; rw [hs]; linarith
    by_contra h'
    obtain ⟨h₁,h₂⟩ := not_or.mp h'
    rcases not_and_or.mp h₁ with h₁|h₁ <;>
      rcases not_and_or.mp h₂ with h₂|h₂ <;>
      linarith [(abs_sub_le_iff.mp (hd j)).1,(abs_sub_le_iff.mp (hd k)).1]
  rcases hex with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hz : border u x j = border u y j := (clamp_full h₁).trans (clamp_full h₂).symm
    rw [hz,sub_self,abs_zero,zero_add]
    linarith only [aux k hik hyk,hl]
  · have hz : border u x k = border u y k := (clamp_full h₁).trans (clamp_full h₂).symm
    rw [hz,sub_self,abs_zero,add_zero]
    linarith only [aux j hij hyj,hl]

theorem estimate_arm (hu : 0 ≤ u) (hx : Admissible u x) (hy : Admissible u y)
    (hi : x i ≤ 0) (hxy : x i ≤ y i) (hrest : ∀ j, i ≠ j → 0 ≤ y j)
    (hd : ∀ a, |x a-y a| ≤ d) : Estimate u x y d := by
  obtain ⟨j,k,hij,hik,hjk⟩ := other i
  have hxj := hx.off_arm hi hij
  have hxk := hx.off_arm hi hik
  have hyj := hrest j hij
  have hyk := hrest k hik
  have h := sorted_arm hu hx hy hij hik hjk hi hxy hyj hyk hd
  have hm : arm y i ≤ arm x i := max_le_max (neg_le_neg hxy) le_rfl
  have ho : outer u y i ≤ outer u x i := max_le_max (sub_le_sub_right hm u) le_rfl
  have h₀ : 0 ≤ border u y i := clamp_nonneg hu _
  have h₁ : 0 ≤ low (border u y) := low_nonneg (fun _ => clamp_nonneg hu _)
  have h₂ : border u y i ≤ d - (arm x i - arm y i) := by
    have hs : arm x i = -x i := max_eq_left (neg_nonneg.mpr hi)
    apply le_trans (min_le_left _ _)
    rw [hs]
    by_cases ht : 0 ≤ y i
    · rw [max_eq_left ht, zero_arm y ht]
      linarith [(abs_sub_le_iff.mp (hd i)).2]
    have ht' := le_of_not_ge ht
    rw [max_eq_right ht', arm, max_eq_left (neg_nonneg.mpr ht')]
    linarith [(abs_sub_le_iff.mp (hd i)).2]
  have h₃ : border u x i = 0 := clamp_zero hu hi
  have h₄ : min (arm x i) u + outer u x i = arm x i := decompose _ _
  have h₅ : min (arm y i) u + outer u y i = arm y i := decompose _ _
  simp only [Estimate,penalty,span,sum3 _ hij hik hjk,zero_arm _ hxj,zero_arm _ hxk,
    zero_arm _ hyj,zero_arm _ hyk,zero_outer hu _ hxj,zero_outer hu _ hxk,
    zero_outer hu _ hyj,zero_outer hu _ hyk,sub_self,abs_zero,add_zero,
    h₃,low_arm hu hi,zero_sub,abs_neg,abs_of_nonneg h₀,abs_of_nonneg h₁,
    abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr ho)]
  linarith only [h,h₂,h₄,h₅,low_le (border u y) i]

end QGCT.TensorPricing.Rounding
