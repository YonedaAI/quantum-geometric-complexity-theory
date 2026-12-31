module

public import QGCT.Rotor.Continuity

/-!
# A degree-one norm test sufficient to expose every finite cutoff
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def sumTest : Test Unit Unit := fun _ =>
  [⟨(),1,[false]⟩,⟨(),1,[true]⟩]

def gain (z : Circle) : ℝ := 2 + 2 * (z:ℂ).re

theorem gain_one : gain 1 = 4 := by norm_num [gain]

theorem gain_small (n : ℕ) : gain (point n) < 4 := by
  have h : (point n : ℂ).re < 1 := (le_abs_self _).trans_lt (small n)
  rw [gain]
  linarith

theorem square (z : Circle) : ‖1 + (z:ℂ)‖^2 = gain z := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [Complex.sq_norm,Complex.normSq_apply,gain]
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,zero_add]
  linarith

theorem sum_eq (z : Circle) (v : Unit → Plane) :
    act (fiber z) sumTest v () =
      !₂[conj (1+(z:ℂ)) * v () 1, (1+(z:ℂ)) * v () 0] := by
  ext i
  fin_cases i <;> simp [act,fiber,spin,sumTest,row,run,add_mul]

theorem energy_sum (z : Circle) (v : Unit → Plane) :
    energy (act (fiber z) sumTest v) = gain z * energy v := by
  simp only [energy,Fintype.sum_unique,show (default : Unit) = () from rfl,sum_eq,coordinates]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    norm_mul,Complex.norm_conj,mul_pow,square]
  ring

theorem bound_iff (z : Circle) (C : ℝ) : Bounds (fiber z) sumTest C ↔ gain z ≤ C := by
  constructor
  · intro h
    let v : Unit → Plane := fun _ => !₂[1,0]
    have he : energy v = 1 := by simp [v,energy,coordinates]
    have hh := h v
    rwa [energy_sum,he,mul_one,mul_one] at hh
  intro h v
  rw [energy_sum]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)

theorem all_bound_iff (C : ℝ) : CircleBound sumTest C ↔ 4 ≤ C := by
  constructor
  · intro h
    simpa only [gain_one] using (bound_iff 1 C).mp (h 1)
  intro h z
  apply (bound_iff _ _).mpr
  have hh := Complex.re_le_norm (z:ℂ)
  rw [Circle.norm_coe] at hh
  unfold gain
  linarith

theorem finite_defect {S : Set ℕ} (h : S.Finite) (hne : S.Nonempty) :
    ∃ C < (4:ℝ), ∀ n ∈ S, Bounds (fiber (point n)) sumTest C := by
  obtain ⟨m,_,hm⟩ := h.exists_maximalFor (fun n => gain (point n)) S hne
  refine ⟨gain (point m),gain_small m,fun n hn => (bound_iff _ _).mpr ?_⟩
  exact le_of_not_gt fun hlt => hlt.not_ge (hm hn hlt.le)

end QGCT.Rotor
