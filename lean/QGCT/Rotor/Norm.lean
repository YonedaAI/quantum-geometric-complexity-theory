module

public import QGCT.Rotor.Fiber

/-!
# Every matrix norm inequality transfers from the spin circle
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I O : Type*} {n : ℕ}

theorem energy_record [Fintype I] (A : Experiment E) (u : Fin n → E)
    (hp : ∀ v, (∑ i, ‖⟪u i,v⟫_ℂ‖^2) = ‖v‖^2) (v : I → E) :
    (∑ i, energy (record A (u i) ∘ v)) = 2 * energy v := by
  simp only [energy,Function.comp_apply,coordinates]
  rw [Finset.sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [record,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val_zero,Matrix.cons_val_one,
    WithLp.ofLp_toLp]
  rw [sum_add_distrib,hp,hp,LinearIsometry.norm_map,two_mul]

variable [Fintype I] [Fintype O] {p : Test I O} {C : ℝ}

def CircleBound (p : Test I O) (C : ℝ) := ∀ z : Circle, Bounds (fiber z) p C

theorem finite_norm [FiniteDimensional ℂ E] (h : CircleBound p C) (A : Experiment E) :
    Bounds A p C := by
  obtain ⟨m,u,z,he,hp⟩ := frame (motion A)
  intro v
  have hh (i : Fin m) :
      energy (record A (u i) ∘ act A p v) ≤ C * energy (record A (u i) ∘ v) := by
    let q := readout (he i)
    change energy (q.map ∘ act A p v) ≤ C * energy (q.map ∘ v)
    rw [q.actions]
    exact h (z i) _
  have hs := sum_le_sum (s := univ) (fun i _ => hh i)
  rw [← mul_sum,energy_record _ _ hp,energy_record _ _ hp] at hs
  linarith only [hs]

end QGCT.Rotor
