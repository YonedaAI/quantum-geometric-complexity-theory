module

public import QGCT.Ensemble.Range

/-!
# Reconstructing a qubit angle by binary folding
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

def angle (A : Spin) := arccos (half A)

variable {A B : Spin}

theorem cos_angle (ha : Special A) : cos (angle A) = half A :=
  cos_arccos (abs_le.mp (bounded ha)).1 (abs_le.mp (bounded ha)).2

theorem fold_plus (ha : Special A) (hp : 0 ≤ half A) : angle (A^2) = 2*angle A := by
  have hl := arccos_nonneg (half A)
  have hu := arccos_le_pi_div_two.mpr hp
  rw [angle,square ha,← cos_angle ha,← cos_two_mul]
  exact arccos_cos (by unfold angle; linarith) (by unfold angle; linarith)

theorem fold_minus (ha : Special A) (hp : half A ≤ 0) : angle (A^2) = 2*π-2*angle A := by
  have hl := pi_div_two_le_arccos.mpr hp
  have hu := arccos_le_pi (half A)
  rw [angle,square ha,← cos_angle ha,← cos_two_mul,← cos_two_pi_sub]
  exact arccos_cos (by unfold angle; linarith) (by unfold angle; linarith)

theorem unfold_distance (ha : Special A) (hb : Special B)
    (h : half A ≤ 0 ↔ half B ≤ 0) :
    |angle (A^2)-angle (B^2)| = 2 * |angle A-angle B| := by
  by_cases hn : half A ≤ 0
  · rw [fold_minus ha hn,fold_minus hb (h.mp hn),
      show 2*π-2*angle A-(2*π-2*angle B) = -(2*(angle A-angle B)) by ring,
      abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [fold_plus ha (le_of_not_ge hn),fold_plus hb (le_of_not_ge (mt h.mpr hn)),
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem reconstruct {R : Spin → Spin → Prop}
    (hs : ∀ {X Y}, R X Y → Special X ∧ Special Y)
    (hc : ∀ {X Y}, R X Y → R (X^2) (Y^2))
    (hf : ∀ {X Y}, R X Y → (half X ≤ 0 ↔ half Y ≤ 0))
    (h : R A B) : half A = half B := by
  have hi (n : ℕ) : ∃ X Y, R X Y ∧ |angle X-angle Y| = 2^n * |angle A-angle B| := by
    induction n with
    | zero => exact ⟨A,B,h,by simp⟩
    | succ n ih =>
      obtain ⟨X,Y,hxy,hd⟩ := ih
      exact ⟨_,_,hc hxy,by
        rw [unfold_distance (hs hxy).1 (hs hxy).2 (hf hxy),hd,pow_succ',mul_assoc]⟩
  rw [← cos_angle (hs h).1,← cos_angle (hs h).2]
  congr 1
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (π / |angle A-angle B|) (by norm_num : (1:ℝ)<2)
  obtain ⟨X,Y,_,he⟩ := hi n
  have hb : |angle X-angle Y| ≤ π := by
    unfold angle
    exact abs_le.mpr ⟨by linarith [arccos_nonneg (half X),arccos_le_pi (half Y)],
      by linarith [arccos_nonneg (half Y),arccos_le_pi (half X)]⟩
  exact (not_lt_of_ge (he ▸ hb)) ((div_lt_iff₀ hd).mp hn)

end QGCT.Ensemble
