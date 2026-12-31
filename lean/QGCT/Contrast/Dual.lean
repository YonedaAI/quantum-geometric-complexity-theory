module

public import QGCT.Contrast.Shift
public import QGCT.Factorization.Projection

/-!
# The orthogonal witness controls rank times squared energy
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
variable {n : ℕ} [NeZero n]

abbrev Board (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
def pairing (A : Board n) := ∑ i, ∑ j, rot i j * A i j
def energy (A : Board n) := ∑ i, ∑ j, (A i j)^2
def order (n : ℕ) : Board n := Matrix.of sign

theorem cauchy {I : Type*} [Fintype I] (x y : I → H) :
    (∑ i, ⟪x i,y i⟫)^2 ≤ (∑ i, ‖x i‖^2) * ∑ i, ‖y i‖^2 := by
  have h : |∑ i, ⟪x i,y i⟫| ≤ ∑ i, ‖x i‖*‖y i‖ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  exact h2.trans (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))

theorem dual {A : Board n} {x y : Fin n → H} (h : ∀ i j, ⟪x i,y j⟫ = A i j) :
    (pairing A)^2 ≤ (∑ i, ‖x i‖^2) * ∑ j, ‖y j‖^2 := by
  have hb := cauchy x (fun i => ∑ j, rot i j • y j)
  rw [energy_preserved] at hb
  simpa only [inner_sum,real_inner_smul_right,h,pairing] using hb

theorem dual_rank (A : Board n) : (pairing A)^2 ≤ A.rank * energy A := by
  obtain ⟨_,x,y,h,hx,hy⟩ := coordinates A
  have hb := dual h
  simp only [hx,hy] at hb
  unfold energy
  rw [sum_comm]
  exact hb

theorem dual_budget {A : Board n} {b : ℝ} (h : Budget A b) :
    pairing A ≤ n * b := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := h
  have hx' : (∑ i, ‖x i‖^2) ≤ n*b := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => hx i))
  have hy' : (∑ i, ‖y i‖^2) ≤ n*b := by
    simpa using (sum_le_sum (s:=univ) (fun i _ => hy i))
  have h0 : 0 ≤ ∑ i, ‖y i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := (dual hxy).trans (mul_le_mul hx' hy' h0 (h0.trans hy'))
  nlinarith only [h0.trans hy',h1]

theorem rot_mass (n : ℕ) [NeZero n] :
    (∑ i : Fin n, ∑ j : Fin n, |rot i j|) = n*width n := by
  rw [sum_comm]
  simp only [col_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem order_value (n : ℕ) [NeZero n] : pairing (order n) = n*width n := by
  simp only [pairing,order,Matrix.of_apply,signed,rot_mass]
end QGCT.Contrast
