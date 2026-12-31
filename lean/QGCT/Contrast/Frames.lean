module

public import QGCT.Contrast.Dual

/-!
# An exact Euclidean factorization and its matching lower bound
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
variable {n : ℕ} [NeZero n]

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n × Bool)
def wave (u : Fin n → ℝ) : Space n :=
  WithLp.toLp 2 fun a => √(weight a.1) * (if a.2 then sin (u a.1) else cos (u a.1))

theorem wave_inner (u v : Fin n → ℝ) :
    ⟪wave u,wave v⟫ = ∑ a, weight a * cos (u a-v a) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_bool,Real.inner_apply,wave,WithLp.ofLp_toLp,
    ↓reduceIte,Bool.false_eq_true,cos_sub]
  linear_combination (sin (v a)*sin (u a) + cos (v a)*cos (u a)) *
    Real.sq_sqrt (weight_pos a).le

theorem wave_energy (u : Fin n → ℝ) : ‖wave u‖^2 = width n := by
  rw [←real_inner_self_eq_norm_sq,wave_inner]
  simp [width]

def left (i : Fin n) := wave fun a : Fin n => mode a.val (node i)
def right (j : Fin n) := wave fun a : Fin n => mode a.val (j.val*gap n) + π/2

theorem factor (i j : Fin n) : ⟪left i,right j⟫ = sign i j := by
  rw [left,right,wave_inner,←expansion i j]
  refine sum_congr rfl fun k _ => ?_
  rw [show mode k.val (node i) - (mode k.val (j.val*gap n) + π/2) =
         mode k.val (θ i j) - π/2 by unfold mode node θ angle; ring,
      cos_sub_pi_div_two]

theorem scale_frame {t : ℝ} (ht : 0 ≤ t) (n : ℕ) [NeZero n] :
    Budget (t • order n) (t*width n) := by
  refine ⟨Fin n × Bool,inferInstance,fun i => √t • left i,fun j => √t • right j,?_,?_,?_⟩
  · intro i j
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,
      ←sq,Real.sq_sqrt ht,factor]
    rfl
  · intro i
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht,left,wave_energy]
  intro j
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht,right,wave_energy]

theorem optimum (n : ℕ) [NeZero n] :
    IsLeast {b | Budget (order n) b} (width n) := by
  have hb : Budget (order n) (width n) := by
    simpa using scale_frame (t:=1) (by norm_num) n
  refine ⟨hb, fun b h => ?_⟩
  have hh := dual_budget (A:=order n) h
  rw [order_value] at hh
  exact le_of_mul_le_mul_left hh (size_pos n)
end QGCT.Contrast
