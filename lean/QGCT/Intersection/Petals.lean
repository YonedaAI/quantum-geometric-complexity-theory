module

public import QGCT.Intersection.FiniteUpper
public import QGCT.Intersection.Sunflower

/-!
# Equiangular petals and their normalized sum
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

namespace Petals

variable [Fintype I] [Nonempty I] {d : ℝ} {f : I → H}

def row (I : Type*) [Fintype I] (d : ℝ) := 1+((Fintype.card I:ℝ)-1)*d

theorem row_pos (I : Type*) [Fintype I] [Nonempty I] (hd : 0 ≤ d) : 0 < row I d := by
  have hi : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α:=I)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_nonneg.mpr hi) hd)

structure Array (I H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : ℝ) where
  vec : I → H
  unit (i) : ‖vec i‖ = 1
  angle {i j} : i ≠ j → inner ℝ (vec i) (vec j) = d

def exampleArray (I : Type*) [Fintype I] (hd : 0 ≤ d) (hu : d ≤ 1) :
    Array I (Indicator.Ambient I) d where
  vec i := Indicator.dir d {i}
  unit i := Indicator.unit hd hu (Set.singleton_nonempty _)
  angle h := Indicator.apart hd hu (by
    rintro ⟨x,hx,hy⟩
    exact h ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)))

variable (V : Array I H d)

def axis := (‖∑ i, V.vec i‖⁻¹:ℝ) • ∑ i, V.vec i

omit [Nonempty I] in
theorem row_sum (i : I) : inner ℝ (V.vec i) (∑ j, V.vec j) = row I d := by
  rw [inner_sum]
  have he (j : I) : inner ℝ (V.vec i) (V.vec j) = d + if i = j then 1-d else 0 := by
    by_cases h : i = j
    · subst j; simp [V.unit]
    rw [V.angle h,ite_eq_right h,add_zero]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul,row]
  ring

omit [Nonempty I] in
theorem total_sq : ‖∑ i, V.vec i‖^2 = Fintype.card I * row I d := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [row_sum,sum_const,card_univ,nsmul_eq_mul]

theorem axis_ne (hd : 0 ≤ d) : ‖∑ i, V.vec i‖ ≠ 0 := by
  have hr := row_pos I hd
  have hh : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α:=I)
  intro he
  exact (mul_pos hh hr).ne' (by rw [← total_sq V,he];norm_num)

theorem axis_unit (hd : 0 ≤ d) : ‖axis V‖ = 1 := by
  rw [axis,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (axis_ne V hd)]

theorem axis_angle (hd : 0 ≤ d) (i : I) :
    Fintype.card I*(inner ℝ (V.vec i) (axis V))^2 = row I d := by
  have hr := axis_ne V hd
  rw [axis,real_inner_smul_right,row_sum,mul_pow,inv_pow]
  field_simp
  rw [total_sq]
  ring

end Petals
end QGCT.Intersection
