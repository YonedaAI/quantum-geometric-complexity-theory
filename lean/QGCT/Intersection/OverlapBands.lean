module

public import QGCT.Intersection.Incidence

/-!
# Overlap bounds for intersecting and disjoint events
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Indicator

def level (t : ℝ) := sharp - 1/(50*t)

variable {t d : ℝ} [Fintype X] {A B : Set X}

theorem level_bounds (ht : 1 ≤ t) : 71/100 ≤ level t ∧ level t ≤ sharp := by
  have ht' : 0 < t := by linarith
  have hi : 1/(50*t) ≤ 1/50 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold level
  exact ⟨by linarith [sharp_bounds.1], sub_le_self _ (by positivity)⟩

theorem small (ht : 1 ≤ t) (ht' : (Fintype.card X:ℝ) ≤ t^2)
    (ha : A.Nonempty) (hs : A ⊆ B) :
    bar (level t) ≤ inner ℝ (dir (level t) B) (dir (level t) A) := by
  have h₁ := mass_one ha
  have h₂ := mass_mono hs
  have h₃ : mass B ≤ t := by
    have hc : (B.toFinset.card:ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ B.toFinset
    nlinarith [mass_sq B]
  have hp : 0 < t := by linarith
  have h₄ : 1/t ≤ mass A / mass B := by
    rw [div_le_div_iff₀ hp (by linarith)]
    nlinarith
  obtain ⟨hl,hu⟩ := level_bounds ht
  have hu' := hu.trans sharp_lt.le
  rw [overlap_sub (by linarith) hu' ha hs,bar]
  refine add_le_add le_rfl ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hu'))
  have h₅ : 12*(sharp-level t) = (12/50)*(1/t) := by unfold level; ring
  rw [h₅]
  exact mul_le_mul_of_nonneg_right (by linarith [sharp_bounds.2]) (by positivity)

theorem large (hd : 0 ≤ d) (hu : d ≤ 1) (A B : Set X) :
    d ≤ inner ℝ (dir d A) (dir d B) := by
  rw [overlap_exact hd hu]
  have hp := mass_pos A
  have hq := mass_pos B
  have hr := mass_pos (A ∩ B)
  have hs := sub_nonneg.mpr hu
  exact le_add_of_nonneg_right (by positivity)

theorem toward (hd : 0 ≤ d) (hu : d ≤ 1) (h : (A ∩ B).Nonempty) :
    inner ℝ (dir d A) (dir d B) ≤ inner ℝ (dir d A) (dir d (A ∩ B)) := by
  rw [overlap_exact hd hu, overlap_sub hd hu h Set.inter_subset_left]
  have hr := mass_pos (A ∩ B)
  have hs := sub_nonneg.mpr hu
  have hp := mass_pos A
  have hq := mass_one h
  have hc := mass_mono (show A ∩ B ⊆ B from Set.inter_subset_right)
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
    ((div_le_one (by linarith)).mpr hc))

theorem apart (hd : 0 ≤ d) (hu : d ≤ 1) (h : ¬(A ∩ B).Nonempty) :
    inner ℝ (dir d A) (dir d B) = d := by
  rw [overlap_exact hd hu, Set.not_nonempty_iff_eq_empty.mp h]
  have he : mass (∅ : Set X) = 0 := by simp [mass]
  simp [he]

end Indicator
end QGCT.Intersection
