module

public import QGCT.Ensemble.Commutator

/-!
# Product tests for exact projective order two
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

variable {A X : Spin} {r c : ℝ}

theorem component (Q : BasisChange) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    ∃ X, Special X ∧ ‖switch Q X 0 1‖^2 = r := by
  let Y := frame (√(1-r)) (√r)
  have h : Special Y := by
    apply frame_special
    rw [Complex.norm_of_nonneg (sqrt_nonneg _),Complex.norm_of_nonneg (sqrt_nonneg _),
      sq_sqrt (sub_nonneg.mpr hr.2),sq_sqrt hr.1,sub_add_cancel]
  refine ⟨_,switch_special (star Q) h,?_⟩
  have he := restore (star Q) Y
  rw [star_star] at he
  rw [he]
  change ‖(↑(√r):ℂ)‖^2 = r
  rw [Complex.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hr.1]

theorem strict (h : Special A) (hn : ¬ Central A) : (half A)^2 < 1 := by
  rw [central_iff h] at hn
  exact lt_of_le_of_ne (by nlinarith [abs_le.mp (bounded h)]) hn

theorem attainable (ha : Special A) (hn : ¬ Central A)
    (hl : 2*(half A)^2-1 ≤ c) (hu : c ≤ 1) :
    ∃ X, Special X ∧ half (bracket A X) = c := by
  obtain ⟨Q,z,hz,he⟩ := eigenbasis ha
  have hp : 0 < 2*(1-(half A)^2) := by linarith [strict ha hn]
  obtain ⟨U,hU,hr⟩ := component Q (r := (1-c)/(2*(1-(half A)^2)))
    ⟨div_nonneg (sub_nonneg.mpr hu) hp.le,(div_le_one hp).mpr (by linarith)⟩
  refine ⟨U,hU,?_⟩
  rw [formula he hz hU,hr,mul_div_cancel₀ _ hp.ne',sub_sub_cancel]

theorem limit (ha : Special A) (hx : Special X) :
    2*(half A)^2-1 ≤ half (bracket A X) := by
  obtain ⟨Q,z,hz,he⟩ := eigenbasis ha
  have hu := (switch_special Q hx).unit
  have hh : ‖switch Q X 0 1‖^2 ≤ 1 := by linarith [sq_nonneg ‖switch Q X 0 0‖]
  have hp : 0 ≤ 2*(1-(half A)^2) := by nlinarith [abs_le.mp (bounded ha)]
  rw [formula he hz hx]
  linarith [mul_le_mul_of_nonneg_left hh hp]

theorem crossing (ha : Special A) :
    (∃ X, Special X ∧ half (bracket A X) = 0) ↔ half (A^2) ≤ 0 := by
  rw [square ha]
  constructor
  · rintro ⟨X,hx,he⟩
    exact (limit ha hx).trans_eq he
  intro h
  exact attainable ha (by rw [central_iff ha]; linarith) h zero_le_one

end QGCT.Ensemble
