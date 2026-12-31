module

public import QGCT.Masking.QueryFreeIntegrated

/-!
# Quadratic control of gate propagation

For a unitary with at most D nonzero entries per column, the
entrywise absolute matrix has Euclidean operator norm at most √D.
This uses the unit row norms and the column support counts, with no
restriction on the number of nonzero entries in each row.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Dense.Quadratic

open Cycles (Entry)

variable {I : Type} [Fintype I] {p : ℕ}

abbrev Vector (I : Type) := EuclideanSpace ℂ I

def push (A : Module.End ℂ (Vector I)) (w : I → ℝ) (j : I) :=
  ∑ i, w i * ‖Entry A i j‖

def rows (A : Module.End ℂ (Vector I)) :=
  ∀ j, ∑ i, ‖Entry A i j‖^2 ≤ 1

theorem from_dual {A D : Module.End ℂ (Vector I)}
    (h : ∀ x y, inner ℂ (D x) y = inner ℂ x (A y)) (hd : ∀ x, ‖D x‖ ≤ ‖x‖) : rows A := by
  let e := EuclideanSpace.basisFun I ℂ
  intro j
  have he (i : I) : ‖Entry A i j‖ = ‖D (e j) i‖ := by
    have hh := congrArg norm (h (e j) (e i))
    simpa only [e,Entry,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right,map_one,one_mul,Complex.norm_conj] using hh.symm
  simp_rw [he]
  rw [← EuclideanSpace.norm_sq_eq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hd _) _).trans_eq (by rw [e.norm_eq_one,one_pow])

theorem unitary_rows (U : Vector I ≃ₗᵢ[ℂ] Vector I) : rows U.toLinearEquiv.toLinearMap := by
  apply from_dual (D := U.symm.toLinearEquiv.toLinearMap)
  · intro x y
    change inner ℂ (U.symm x) y = inner ℂ x (U y)
    rw [← U.inner_map_map,U.apply_symm_apply]
  exact fun x => (U.symm.norm_map x).le

theorem effect_rows {A : Module.End ℂ (Vector I)} (hs : A.IsSymmetric) (he : IsEffect A) :
    rows A := by
  apply from_dual (D := A) hs
  apply contraction_of_symmetric hs
  exact fun x => ⟨(neg_nonpos.mpr (sq_nonneg _)).trans (he x).1,(he x).2⟩

theorem push_squared {A : Module.End ℂ (Vector I)} (h : rows A) (w : I → ℝ) (j : I) :
    push A w j ^ 2 ≤ ∑ i, if Entry A i j = 0 then 0 else w i ^ 2 := by
  let C i := if Entry A i j = 0 then 0 else w i
  have he (i) : w i * ‖Entry A i j‖ = C i * ‖Entry A i j‖ := by
    by_cases hi : Entry A i j = 0 <;> simp [C,hi]
  unfold push
  simp_rw [he]
  apply (sum_mul_sq_le_sq_mul_sq univ C (fun i => ‖Entry A i j‖)).trans
  apply (mul_le_of_le_one_right (sum_nonneg fun i _ => sq_nonneg (C i)) (h j)).trans
  exact sum_le_sum fun i _ => by unfold C; split_ifs <;> simp

theorem push_le {A : Module.End ℂ (Vector I)} (h : rows A) {w : I → ℝ} {L : ℝ}
    (hl : 0 ≤ L) (hw : ∑ i, w i ^ 2 ≤ L ^ 2) (j : I) :
    push A w j ≤ L := by
  apply le_of_sq_le_sq _ hl
  exact (push_squared h w j).trans ((sum_le_sum fun i _ => by split_ifs <;>
    first | exact sq_nonneg _ | exact le_rfl).trans hw)

theorem push_energy {U : Vector I ≃ₗᵢ[ℂ] Vector I}
    (h : ∀ i, Support (U (EuclideanSpace.basisFun I ℂ i)) p) (w : I → ℝ) :
    ∑ j, push U.toLinearEquiv.toLinearMap w j ^ 2 ≤ (∑ i, w i ^ 2) * 2^p := by
  apply (sum_le_sum (s := univ) fun j _ => push_squared (unitary_rows U) w j).trans
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i _
  let z j := Entry U.toLinearEquiv.toLinearMap i j
  have he : ∑ j, (if z j = 0 then 0 else w i ^ 2) =
      (#{j | z j ≠ 0}:ℝ) * w i ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    simp [ite_not]
  rw [show ∑ j, (if Entry U.toLinearEquiv.toLinearMap i j = 0 then 0 else w i ^ 2) = _
    from he,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show #{j | z j ≠ 0} ≤ 2^p from h i))
    (sq_nonneg _)

end Coherent.Dense.Quadratic

end QGCT.Masking
