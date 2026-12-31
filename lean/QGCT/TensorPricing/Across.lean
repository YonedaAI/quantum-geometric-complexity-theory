module

public import QGCT.TensorPricing.ArmEdges

/-!
# Edges between different arms and the complete metric estimate

The same constant works at every scale. The parameter u can be zero,
which recovers the half-perimeter bound with no median gap.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset

namespace QGCT.TensorPricing.Rounding

variable {u d : ℝ} {x y : Signal} {i j : Fin 3}

theorem estimate_between (hu : 0 ≤ u) (hx : Admissible u x) (hy : Admissible u y)
    (hij : i ≠ j) (hi : x i ≤ 0) (hj : y j ≤ 0)
    (hd : ∀ a, |x a-y a| ≤ d) : Estimate u x y d := by
  obtain ⟨k,hik,hjk⟩ := third i j hij
  have hxj := hx.off_arm hi hij
  have hxk := hx.off_arm hi hik
  have hyi := hy.off_arm hj hij.symm
  have hyk := hy.off_arm hj hjk
  let L := d - (arm x i + arm y j)
  have hs : arm x i = -x i := max_eq_left (neg_nonneg.mpr hi)
  have ht : arm y j = -y j := max_eq_left (neg_nonneg.mpr hj)
  have h₁ : x j ≤ arm x i + L := by
    unfold L; rw [ht]; linarith [(abs_sub_le_iff.mp (hd j)).1]
  have h₂ : y i ≤ arm y j + L := by
    unfold L; rw [hs]; linarith [(abs_sub_le_iff.mp (hd i)).2]
  have hL : 0 ≤ L := by linarith [hx.pair _ _ hij]
  have h₃ : |border u x k - border u y k| ≤ L := by
    rcases le_total u L with he|he
    · exact (clamp_range hu _ _).trans he
    have hX := hx.excess
    have hY := hy.excess
    rw [sum3 _ hij hik hjk] at hX hY
    have hx' : u ≤ x k := by linarith
    have hy' : u ≤ y k := by linarith
    rw [border,border,clamp_full hx',clamp_full hy',sub_self,abs_zero]
    exact hL
  have h₄ : border u y i ≤ min (arm y j) u + L := clamp_cap (le_max_right _ _) hL h₂
  have h₅ : border u x j ≤ min (arm x i) u + L := clamp_cap (le_max_right _ _) hL h₁
  have h₆ : border u x i = 0 := clamp_zero hu hi
  have h₇ : border u y j = 0 := clamp_zero hu hj
  have h₈ : min (arm x i) u + outer u x i = arm x i := decompose _ _
  have h₉ : min (arm y j) u + outer u y j = arm y j := decompose _ _
  have hb (x : Signal) (i) : 0 ≤ border u x i := clamp_nonneg hu _
  have ha (x : Signal) (i) : 0 ≤ arm x i := le_max_right _ _
  have ho (x : Signal) (i) : 0 ≤ outer u x i := le_max_right _ _
  simp only [Estimate,penalty,span,sum3 _ hij hik hjk,zero_arm _ hxj,zero_arm _ hxk,
    zero_arm _ hyi,zero_arm _ hyk,zero_outer hu _ hxj,zero_outer hu _ hxk,
    zero_outer hu _ hyi,zero_outer hu _ hyk,sub_self,abs_zero,add_zero,h₆,h₇,
    low_arm hu hi,low_arm hu hj,zero_sub,sub_zero,abs_neg,abs_of_nonneg (hb _ _),
    abs_of_nonneg (ha _ _),abs_of_nonneg (ho _ _)]
  unfold L at hL h₃ h₄ h₅
  linarith only [hL,h₃,h₄,h₅,h₈,h₉]

theorem estimate (hu : 0 ≤ u) (hx : Admissible u x) (hy : Admissible u y)
    (hd : ∀ a, |x a-y a| ≤ d) : Estimate u x y d := by
  have hd' (a : Fin 3) : |y a-x a| ≤ d := (abs_sub_comm _ _).trans_le (hd a)
  by_cases hX : ∀ i, 0 ≤ x i
  · by_cases hY : ∀ i, 0 ≤ y i
    · exact estimate_centre hu hX hY hd
    push Not at hY
    obtain ⟨i,hi⟩ := hY
    exact estimate_swap (estimate_arm hu hy hx hi.le (hi.le.trans (hX _)) (fun j _ => hX j) hd')
  push Not at hX
  obtain ⟨i,hi⟩ := hX
  by_cases hY : ∀ j, 0 ≤ y j
  · exact estimate_arm hu hx hy hi.le (hi.le.trans (hY _)) (fun j _ => hY j) hd
  push Not at hY
  obtain ⟨j,hj⟩ := hY
  by_cases hij : i = j
  · subst j
    rcases le_total (x i) (y i) with h|h
    · exact estimate_arm hu hx hy hi.le h (fun _ => hy.off_arm hj.le) hd
    exact estimate_swap (estimate_arm hu hy hx hj.le h (fun _ => hx.off_arm hi.le) hd')
  exact estimate_between hu hx hy hij hi.le hj.le hd

end QGCT.TensorPricing.Rounding
