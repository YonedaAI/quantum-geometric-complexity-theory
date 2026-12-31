module

public import QGCT.Continuum.Uniform

/-!
# Symmetric rotations and linear coordinates for matrix fields
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

theorem frame_mul (u v w z : ℂ) :
    frame u v * frame w z = frame (u*w-v*conj z) (u*z+v*conj w) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [frame] <;> ring

theorem frame_sub (u v w z : ℂ) :
    frame u v - frame w z = frame (u-w) (v-z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]
  ring

theorem frame_add (u v w z : ℂ) :
    frame u v + frame w z = frame (u+w) (v+z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]
  ring

theorem frame_scale (r : ℝ) (u v : ℂ) :
    r • frame u v = frame ((r:ℂ)*u) ((r:ℂ)*v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame,Complex.real_smul]

theorem frame_id : frame 1 0 = 1 := axis_one

theorem frame_zero : frame 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]

@[fun_prop] theorem frame_continuous {L : Type*} [TopologicalSpace L] {u v : L → ℂ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => frame (u t) (v t)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop

theorem frame_limit {L : Type*} {l : Filter L} {u v : L → ℂ} {w z : ℂ}
    (hu : Tendsto u l (𝓝 w)) (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun t => frame (u t) (v t)) l (𝓝 (frame w z)) :=
  (frame_continuous continuous_fst continuous_snd).continuousAt.tendsto.comp (hu.prodMk_nhds hv)

def Z := D^3

theorem Z_word : Z ∈ programs := programs.pow_mem motion _

theorem Z_unit : Z ∈ unitary Board := (unitary Board).pow_mem D_unit _

theorem Z_apply (t : Site) : Z t = !![1,0;0,-1] := third

theorem Z_reverse : star Z = Z := by
  ext1 t
  change (Z t)ᴴ = Z t
  rw [Z_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem Z_frame (t : Site) (u v : ℂ) :
    Z t * frame u v * Z t = frame u (-v) := by
  rw [Z_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,frame]

end QGCT.Continuum
