module

public import QGCT.Intersection.OverlapBands
public import QGCT.Transfer.Lines

/-!
# A quantitative incidence construction for the nonempty rank profile
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Indicator

variable [Fintype X] {A B : Set X} {t : ℝ}

def observe (t : ℝ) (A : Set X) : End ℝ (Ambient X) :=
  if A.Nonempty then ray (dir (level t) A) else 0

theorem observe_proj (ht : 1 ≤ t) (A : Set X) :
    (observe t A).IsSymmetricProjection := by
  obtain ⟨hl,hu⟩ := level_bounds ht
  unfold observe
  split
  · exact ray_proj (unit (by linarith) (hu.trans sharp_lt.le) ‹_›)
  · exact ⟨show (0 : End ℝ (Ambient X)) * 0 = 0 by simp, by intro x y; simp⟩

theorem active_bound (ht : 1 ≤ t) (ht' : (Fintype.card X:ℝ) ≤ t^2)
    (ha : A.Nonempty) (hb : B.Nonempty) (x : Ambient X) :
    ‖observe t (A ∩ B) x - observe t A (observe t B x)‖ ≤ level t * ‖x‖ := by
  obtain ⟨hl,hs⟩ := level_bounds ht
  have hi : 0 ≤ level t := by linarith
  have hu := hs.trans sharp_lt.le
  have h₁ := unit hi hu ha
  have h₂ := unit hi hu hb
  simp only [observe, ite_eq_left ha, ite_eq_left hb]
  split
  next h =>
    apply incidence_test h₁ h₂ (unit hi hu h) hl hs
      (small ht ht' h Set.inter_subset_left) (small ht ht' h Set.inter_subset_right)
      (large hi hu _ _) (toward hi hu h)
    rw [real_inner_comm (dir _ B) (dir _ A),Set.inter_comm]
    exact toward hi hu (by rwa [Set.inter_comm])
  next h =>
    rw [LinearMap.zero_apply,zero_sub,norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [ray_sq h₁, ray_apply, real_inner_smul_right,apart hi hu h,mul_pow,mul_pow]
    rw [← ray_sq h₂,mul_comm (_ ^ 2) (level t ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Angles.contract (ray_proj h₂) _) 2) (sq_nonneg _)

def lift (ht : 1 ≤ t) (ht' : (Fintype.card X:ℝ) ≤ t^2) :
    ProjectiveLift X ℝ (Ambient X) (level t) where
  obs := observe t
  project := observe_proj ht
  nonneg := by linarith [(level_bounds ht).1]
  defect A B x := by
    have hi : 0 ≤ level t := by linarith [(level_bounds ht).1]
    by_cases ha : A.Nonempty
    · by_cases hb : B.Nonempty
      · exact active_bound ht ht' ha hb x
      rw [Set.not_nonempty_iff_eq_empty.mp hb,Set.inter_empty]
      simp [observe]
      positivity
    rw [Set.not_nonempty_iff_eq_empty.mp ha,Set.empty_inter]
    simp [observe]
    positivity

theorem rank (ht : 1 ≤ t) (ht' : (Fintype.card X:ℝ) ≤ t^2) (A : Set X) :
    (lift ht ht').rank A = if A.Nonempty then 1 else 0 := by
  change finrank ℝ (LinearMap.range (observe t A)) = _
  unfold observe
  split
  next h =>
    have hh : ray (dir (level t) A) = line ℝ (dir (level t) A) := by
      ext1 x; rw [ray_apply,line_apply]
    obtain ⟨hl,hs⟩ := level_bounds ht
    rw [ite_eq_left h,hh,line_rank (𝕜:=ℝ) (unit (by linarith) (hs.trans sharp_lt.le) h)]
  next h => simp [h]

theorem finite_upper (X : Type*) [Fintype X] [Nonempty X] :
    ∃ L : ProjectiveLift X ℝ (Ambient X)
      (sharp - 1/(50*Real.sqrt (Fintype.card X))),
      (∀ A, L.rank A = if A.Nonempty then 1 else 0) ∧
      finrank ℝ (Ambient X) = Fintype.card X + 1 := by
  have ht : 1 ≤ Real.sqrt (Fintype.card X) := by
    have h : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α:=X)
    simpa using Real.sqrt_le_sqrt h
  have he := (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) (Fintype.card X))).ge
  exact ⟨lift ht he,rank ht he,by simp [Ambient]⟩

end Indicator
end QGCT.Intersection
