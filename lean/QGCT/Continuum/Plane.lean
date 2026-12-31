module

public import QGCT.Continuum.Seed

/-!
# All transverse complex phases from a single field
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

theorem axis_step (p : Profile) (z : ℂ) :
    D * horizontal p z * star D = horizontal p (conj phase * z) := by
  ext1 t
  change tick * (p t • frame 0 z) * tickᴴ = p t • frame 0 (conj phase * z)
  rw [mul_smul_comm,smul_mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tick,frame,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem horizontal_add (p : Profile) (u v : ℂ) :
    horizontal p (u+v) = horizontal p u + horizontal p v := by
  ext1 t
  change p t • frame 0 (u+v) = p t • frame 0 u + p t • frame 0 v
  rw [← smul_add,frame_add,add_zero]

theorem horizontal_scale (p : Profile) (r : ℝ) (u : ℂ) :
    horizontal p ((r:ℂ)*u) = r • horizontal p u := by
  ext1 t
  change p t • frame 0 ((r:ℂ)*u) = r • p t • frame 0 u
  rw [smul_comm r,frame_scale r,mul_zero]

theorem independent_pair {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    ∃ a b : ℝ, v = a*z + b*(conj phase*z) := by
  let w := v/z
  have hi : (conj phase).im ≠ 0 := by simp [phase_nonreal]
  let r := w.im / (conj phase).im
  have he : w = (↑(w.re-r*(conj phase).re):ℂ) + r * conj phase := by
    apply Complex.ext
    · simp
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      zero_mul,add_zero,zero_add]
    exact (div_mul_cancel₀ _ hi).symm
  refine ⟨w.re-r*(conj phase).re,r,?_⟩
  rw [← mul_assoc,← add_mul,← he]
  exact (div_mul_cancel₀ _ hz).symm

theorem plane {p : Profile} {u : ℂ} (hu : u ≠ 0)
    (ha : Access closed (horizontal p u)) (v : ℂ) : Access closed (horizontal p v) := by
  have h := ha.conjugate stable (admissible motion) (reverse (admissible motion)) D_unit.2
  rw [axis_step] at h
  obtain ⟨r,s,he⟩ := independent_pair hu v
  rw [he,horizontal_add,horizontal_scale,horizontal_scale]
  exact (ha.smul r).add (h.smul s) stable

theorem c_nonzero : c ≠ 0 := fun he => c_ne (by rw [he,Complex.zero_im])

theorem initial_plane (v : ℂ) : Access closed (horizontal envelope v) :=
  plane (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) c_nonzero) seed v

end QGCT.Continuum
