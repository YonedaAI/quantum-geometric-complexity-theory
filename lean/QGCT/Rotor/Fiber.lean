module

public import QGCT.Rotor.Polynomial

/-!
# A two-dimensional intertwiner for each rotation eigenvector
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Plane := EuclideanSpace ℂ (Fin 2)

theorem coordinates (v : Plane) : ‖v‖^2 = ‖v 0‖^2 + ‖v 1‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]

def spin (z : Circle) : Plane →ₗᵢ[ℂ] Plane where
  toFun v := !₂[conj (z:ℂ) * v 1, (z:ℂ) * v 0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [mul_add]
  map_smul' a v := by
    ext i
    fin_cases i <;> simp <;> ring
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [coordinates,coordinates]
    simp [add_comm]

theorem spin_twice (z : Circle) (v : Plane) : spin z (spin z v) = v := by
  have h : conj (z:ℂ) * (z:ℂ) = 1 := by simp [Complex.conj_mul']
  ext i
  fin_cases i <;> simp [spin,← mul_assoc,h,mul_comm (z:ℂ) (conj (z:ℂ))]

def fiber (z : Circle) : Experiment Plane where
  op b := spin (if b then z else 1)
  twice _ _ := spin_twice _ _

variable (A : Experiment E) (u : E)

def record : E →ₗ[ℂ] Plane where
  toFun v := !₂[⟪u,v⟫_ℂ,⟪u,A.op false v⟫_ℂ]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [inner_add_right]
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [inner_smul_right]

def motion := (A.op false).comp (A.op true)

variable {A u} {z : Circle}

theorem other (he : motion A u = (z:ℂ) • u) :
    A.op true u = (z:ℂ) • A.op false u := by
  change A.op false (A.op true u) = (z:ℂ) • u at he
  have hh := congrArg (A.op false) he
  rwa [A.twice,map_smul] at hh

theorem record_second (he : motion A u = (z:ℂ) • u) (v : E) :
    ⟪u,A.op false (A.op true v)⟫_ℂ = (z:ℂ) * ⟪u,v⟫_ℂ := by
  have hh := (motion A).inner_map_map u v
  rw [he,inner_smul_left] at hh
  have hm := congrArg (fun t : ℂ => (z:ℂ) * t) hh
  rw [← mul_assoc,Complex.mul_conj,Circle.normSq_coe,Complex.ofReal_one,one_mul] at hm
  exact hm

def readout (he : motion A u = (z:ℂ) • u) : Factor A (fiber z) where
  map := record A u
  intertwine b v := by
    ext i
    cases b
    · fin_cases i <;> simp [record,fiber,spin,A.twice]
    have h₁ : ⟪u,A.op true v⟫_ℂ = conj (z:ℂ) * ⟪u,A.op false v⟫_ℂ := by
      rw [← A.symm,other he,inner_smul_left,A.symm]
    fin_cases i <;> simp [record,fiber,spin,h₁,record_second he]

end QGCT.Rotor
