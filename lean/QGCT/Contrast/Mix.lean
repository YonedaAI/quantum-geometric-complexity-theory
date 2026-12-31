module

public import QGCT.Contrast.Sharp

/-!
# Euclidean budgets are convex under direct sums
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
variable {I J S T : Type} [Fintype S] [Fintype T]
variable {A B : Matrix I J ℝ} {a b t : ℝ}

def join (x : Vectors S) (y : Vectors T) : Vectors (S ⊕ T) :=
  WithLp.toLp 2 (Sum.elim (fun i => x i) (fun j => y j))

theorem join_inner (x u : Vectors S) (y v : Vectors T) :
    ⟪join x y, join u v⟫ = ⟪x,u⟫ + ⟪y,v⟫ := by
  simp only [PiLp.inner_apply,Fintype.sum_sum_type,join,
    Sum.elim_inl, Sum.elim_inr]

theorem join_energy (x : Vectors S) (y : Vectors T) :
    ‖join x y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [←real_inner_self_eq_norm_sq, join_inner]

theorem budget_add (ha : Budget A a) (hb : Budget B b) : Budget (A+B) (a+b) := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := ha
  obtain ⟨T,g,u,v,huv,hu,hv⟩ := hb
  refine ⟨S ⊕ T,inferInstance,fun i => join (x i) (u i),fun j => join (y j) (v j),?_,?_,?_⟩
  · intro i j
    rw [join_inner,hxy,huv,Matrix.add_apply]
  · intro i
    rw [join_energy]
    exact add_le_add (hx i) (hu i)
  intro j
  rw [join_energy]
  exact add_le_add (hy j) (hv j)

theorem budget_scale (ht : 0 ≤ t) (ha : Budget A a) : Budget (t • A) (t*a) := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := ha
  refine ⟨S,f,fun i => Real.sqrt t • x i,fun j => Real.sqrt t • y j,?_,?_,?_⟩
  · intro i j
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,Real.sq_sqrt ht,hxy]
    rfl
  · intro i
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht]
    exact mul_le_mul_of_nonneg_left (hx i) ht
  intro j
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt ht]
  exact mul_le_mul_of_nonneg_left (hy j) ht

theorem entry_bound (ha : Budget A a) (i : I) (j : J) : |A i j| ≤ a := by
  obtain ⟨S,f,x,y,hxy,hx,hy⟩ := ha
  rw [←hxy]
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖x i‖-‖y j‖), hx i, hy j]

theorem blend (hA : Budget A a) (hB : Budget B a) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Budget ((1-t) • A + t • B) a := by
  have h := budget_add (budget_scale (sub_nonneg.mpr h1) hA) (budget_scale h0 hB)
  rwa [show (1-t)*a+t*a=a by ring] at h
end QGCT.Contrast
