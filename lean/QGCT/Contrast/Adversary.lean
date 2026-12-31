module

public import QGCT.Contrast.Squares

/-!
# A squared-error lower bound for real matrices with arbitrary entries
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable {n : ℕ} [NeZero n] {d a : ℝ} {A : Board n}

def probe (n : ℕ) (a : ℝ) := pool a (joint n) (flat n)

theorem tested (n : ℕ) [NeZero n] (ha : 0 ≤ a) (hu : a ≤ 1) : Law (probe n a) :=
  pooled (law n) (uniform n) ha hu

theorem split_loss (ha : 0 ≤ a) (hu : a ≤ 1) (h : mse (probe n a) (order n) A ≤ d) :
    (1-a)*(l1 (joint n) (order n) A)^2 ≤ d ∧
    a*mse (flat n) (order n) A ≤ d := by
  rw [probe,mse_pool] at h
  constructor
  · refine (mul_le_mul_of_nonneg_left (l1_sq (law n) _ _) (sub_nonneg.mpr hu)).trans ?_
    linarith only [h,mul_nonneg ha (mse_nonneg (uniform n) (order n) A)]
  linarith only [h,mul_nonneg (sub_nonneg.mpr hu) (mse_nonneg (law n) (order n) A)]

theorem mse_rank (ha : 0 < a) (hu : a < 1) (hd : d ≤ (1-a)^3)
    (h : mse (probe n a) (order n) A ≤ d) :
    (a*width n)^2 ≤ (A.rank:ℝ) * (2+2*(d/a)) := by
  obtain ⟨h1,h2⟩ := split_loss ha.le hu.le h
  have hl : l1 (joint n) (order n) A ≤ 1-a := by
    have hs : (l1 (joint n) (order n) A)^2 ≤ (1-a)^2 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
      exact (h1.trans hd).trans_eq (by ring)
    nlinarith only [hs,hu]
  have he : energy A ≤ (n:ℝ)^2 * (2+2*(d/a)) := by
    have hx : mse (flat n) (order n) A ≤ d/a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
    exact (flat_upper A).trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have hr := law_rank hl (by linarith only [ha])
  apply le_of_mul_le_mul_left _ (pow_pos (size_pos n) 2)
  calc
    _ = (n*width n*(1-(1-a)))^2 := by ring
    _ ≤ A.rank * ((n:ℝ)^2 * (2+2*(d/a))) :=
      hr.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    _ = _ := by ring

def slack (d : ℝ) := (1-d)/3

theorem slack_bounds (hd : 0 ≤ d) (hu : d < 1) :
    0 < slack d ∧ slack d < 1 ∧ d ≤ (1-slack d)^3 := by
  have hp : 0 < slack d := by unfold slack;linarith
  have hs : slack d < 1 := by unfold slack;linarith
  refine ⟨hp,hs,?_⟩
  have hh : d = 1-3*slack d := by unfold slack;ring
  nlinarith only [hh,mul_nonneg (sq_nonneg (slack d)) (show 0 ≤ 3-slack d by linarith)]

theorem hard_law (n : ℕ) [NeZero n] (hd : 0 ≤ d) (hu : d < 1) :
    ∃ w : Board n, Law w ∧ ∀ A, mse w (order n) A ≤ d →
      (slack d * width n)^2 ≤ (A.rank:ℝ) * (2+2*(d/slack d)) := by
  obtain ⟨h1,h2,h3⟩ := slack_bounds hd hu
  exact ⟨probe n (slack d),tested n h1.le h2.le,fun _ => mse_rank h1 h2 h3⟩
end QGCT.Contrast
