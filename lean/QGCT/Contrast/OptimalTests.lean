module

public import QGCT.Contrast.Representation

/-!
# The minimum rank of a sharp test on any signed copy of the order
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Contrast

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Factorization
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ} [NeZero n]
variable {U w : Matrix I J ℝ} {t b : ℝ}

def Sharp (w U : Matrix I J ℝ) (n : ℕ) (t : ℝ) :=
  Law w ∧ ∀ A, Budget A (t*width n) → 1-t ≤ l1 w U A

theorem identified (d : Reads U (order n)) (hw : Sharp w U n t) (h0 : 0 < t) (h1 : t < 1) :
    push d.r d.s w = joint n := by
  apply (unique (push_law d.r d.s hw.1) h0 h1).mp
  intro A hA
  rw [←d.l1_eq]
  exact hw.2 _ (read_budget _ _ d.unit hA)

theorem rank_required (d : Reads U (order n)) (hw : Sharp w U n t) (h0 : 0 < t) (h1 : t < 1) :
    (joint n).rank ≤ w.rank := by
  rw [←identified d hw h0 h1]
  exact push_rank ..

theorem lift_joint (e : Reads (order n) U) (t : ℝ) :
    Sharp (push e.r e.s (joint n)) U n t := by
  refine ⟨push_law _ _ (law n),fun A hA => ?_⟩
  rw [←e.l1_eq]
  exact joint_extremal n t _ (read_budget _ _ e.unit hA)

theorem test_rank (d : Reads U (order n)) (e : Reads (order n) U) (h0 : 0 < t) (h1 : t < 1) :
    IsLeast {r | ∃ w, Sharp w U n t ∧ w.rank = r} (if n%2 = 0 then n-1 else n) := by
  rw [←joint_rank]
  have hh := lift_joint e t
  refine ⟨⟨_,hh,le_antisymm (push_rank ..) (rank_required d hh h0 h1)⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact rank_required d hw h0 h1

theorem test_budget (d : Reads U (order n)) (e : Reads (order n) U) {δ : ℝ}
    (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    IsLeast {b | ∃ A, l1 (push e.r e.s (joint n)) U A ≤ δ ∧ Budget A b} ((1-δ)*width n) := by
  refine ⟨?_,?_⟩
  · refine ⟨(1-δ) • U,?_,budget_scale (sub_nonneg.mpr hu) (d.budget (optimum n).1)⟩
    have he (i : I) (j : J) : |U i j| = 1 := by
      have h : U i j = d.p i * sign (d.r i) (d.s j) := congrArg (fun X => X i j) d.eq
      rw [h,abs_mul,abs_sign,d.unit,mul_one]
    have hx (i : I) (j : J) : |U i j - ((1-δ) • U) i j| = δ := by
      rw [Matrix.smul_apply,smul_eq_mul,←one_sub_mul,sub_sub_cancel,abs_mul,he,abs_of_nonneg hd,mul_one]
    simp only [l1,hx,mean_const (push_law _ _ (law n)),le_refl]
  rintro b ⟨A,hA,hb⟩
  rw [←e.l1_eq] at hA
  exact law_lower hA (read_budget _ _ e.unit hb)
end QGCT.Contrast
