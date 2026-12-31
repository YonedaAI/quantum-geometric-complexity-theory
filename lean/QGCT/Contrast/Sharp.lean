module

public import QGCT.Contrast.Law

/-!
# Exact worst-law error and a rank lower bound without entry constraints
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Real Factorization
variable {n : ℕ} [NeZero n] {δ b t : ℝ} {A : Board n}

theorem law_lower (ha : l1 (joint n) (order n) A ≤ δ) (hb : Budget A b) :
    (1-δ)*width n ≤ b := by
  apply le_of_mul_le_mul_left _ (size_pos n)
  calc
    _ = n*width n*(1-δ) := by ring
    _ ≤ n*width n*(1-l1 (joint n) (order n) A) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos (size_pos n) (width_pos n)).le
    _ ≤ _ := (difference A).trans (dual_budget hb)

theorem law_rank (ha : l1 (joint n) (order n) A ≤ δ) (hd : δ ≤ 1) :
    (n * width n * (1-δ))^2 ≤ A.rank * energy A := by
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_left ha 1)
    (mul_pos (size_pos n) (width_pos n)).le
  exact (pow_le_pow_left₀ (mul_nonneg (mul_pos (size_pos n) (width_pos n)).le
    (sub_nonneg.mpr hd)) (h.trans (difference A)) 2).trans (dual_rank A)

theorem exact_budget (n : ℕ) [NeZero n] (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    IsLeast {b | ∃ A, l1 (joint n) (order n) A ≤ δ ∧ Budget A b} ((1-δ)*width n) := by
  refine ⟨⟨(1-δ) • order n,?_,scale_frame (sub_nonneg.mpr h1) _⟩,?_⟩
  · rw [scaled_loss (law n) (by linarith)]
    linarith
  rintro b ⟨_,ha,hb⟩
  exact law_lower ha hb

/-- The law requires the largest possible loss at this budget. -/
def Extremal (w : Board n) (t : ℝ) :=
  ∀ A, Budget A (t*width n) → 1-t ≤ l1 w (order n) A

theorem joint_extremal (n : ℕ) [NeZero n] (t : ℝ) : Extremal (joint n) t := by
  intro A hA
  have h := law_lower (le_refl _) hA
  have := le_of_mul_le_mul_right h (width_pos n)
  linarith

theorem worst (n : ℕ) [NeZero n] (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    IsGreatest {a | ∃ w : Board n, Law w ∧ ∀ A,
      Budget A (t*width n) → a ≤ l1 w (order n) A} (1-t) := by
  refine ⟨⟨joint n,law n,joint_extremal n t⟩,?_⟩
  rintro a ⟨w,hw,ha⟩
  exact (ha _ (scale_frame h0 _)).trans_eq (scaled_loss hw h1)
end QGCT.Contrast
