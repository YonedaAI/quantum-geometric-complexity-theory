module

public import QGCT.Contrast.Variation

/-!
# Identifying support directions in a product of Euclidean balls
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
variable {n : ℕ} {x y : Fin n → H} {D : Board n} {b : ℝ}

theorem parallel {x z : H} (hx : ‖x‖^2 = b) (hb : 0 < b)
    (h : ∀ u : H, ‖u‖^2 ≤ b → ⟪u,z⟫ ≤ ⟪x,z⟫) :
    z = (⟪x,z⟫/b) • x := by
  by_cases hz : z = 0
  · simp [hz]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu := h ((‖x‖/‖z‖) • z) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne',hx])
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,
      show ‖x‖/‖z‖*‖z‖^2 = ‖x‖*‖z‖ by field_simp] at hu
  have he := le_antisymm (real_inner_le_norm x z) hu
  have hsq : ⟪x,z⟫^2 = b * ‖z‖^2 := by rw [he,mul_pow,hx]
  suffices hh : ‖z-(⟪x,z⟫/b) • x‖^2 = 0 by
    simpa [sub_eq_zero] using hh
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x z,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,hx]
  field_simp
  nlinarith only [hsq]

def value (D : Board n) (x y : Fin n → H) :=
  ∑ i, ∑ j, D i j * ⟪x i,y j⟫

def Supports (D : Board n) (x y : Fin n → H) (b : ℝ) :=
  ∀ u v : Fin n → H, (∀ i, ‖u i‖^2 ≤ b) → (∀ i, ‖v i‖^2 ≤ b) →
    value D u v ≤ value D x y

theorem value_transpose (D : Board n) (x y : Fin n → H) :
    value D.transpose y x = value D x y := by
  unfold value
  rw [sum_comm]
  simp only [Matrix.transpose_apply,real_inner_comm]

theorem Supports.transpose (h : Supports D x y b) : Supports D.transpose y x b := by
  intro u v hu hv
  rw [value_transpose,value_transpose]
  exact h v u hv hu

def resultant (D : Board n) (y : Fin n → H) (i : Fin n) := ∑ j, D i j • y j

theorem value_rows (D : Board n) (x y : Fin n → H) :
    value D x y = ∑ i, ⟪x i, resultant D y i⟫ := by
  simp only [value,resultant,inner_sum,real_inner_smul_right]

theorem Supports.normal (h : Supports D x y b)
    (hx : ∀ i, ‖x i‖^2 = b) (hy : ∀ i, ‖y i‖^2 = b) (hb : 0 < b) (i : Fin n) :
    resultant D y i = (⟪x i,resultant D y i⟫/b) • x i := by
  refine parallel (hx i) hb (fun u hu => ?_)
  let v (k : Fin n) := if k = i then u else x k
  have hv (k : Fin n) : ‖v k‖^2 ≤ b := by
    unfold v
    split
    · exact hu
    exact (hx _).le
  have hh := h v y hv (fun _ => (hy _).le)
  rw [value_rows,value_rows,←sub_nonpos,←sum_sub_distrib,sum_eq_single i] at hh
  · simpa [v] using hh
  · intro j _ hj
    simp [v,hj]
  simp
end QGCT.Contrast
