module

public import QGCT.Continuum.Plane

/-!
# Reflection produces a separating polynomial coefficient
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

def weight : Profile :=
  ⟨fun t => 1-2*t.val^2,by fun_prop⟩

theorem weight_injective : Function.Injective weight := by
  intro t s he
  change 1-2*t.val^2 = 1-2*s.val^2 at he
  apply Subtype.ext
  nlinarith [t.property.1,s.property.1]

theorem mix_identity (p : Profile) :
    B * horizontal p c * B = vertical ((2:ℕ) • (envelope*p)) + horizontal (weight*p) c := by
  ext1 t
  have hx : (↑(Real.sqrt (1-t.val^2)):ℂ)^2 = 1-(t.val:ℂ)^2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by nlinarith [t.property.1,t.property.2])]
    simp
  change reflect t.val * (p t • frame 0 c) * reflect t.val =
    ((2:ℕ) • (mix t*p t)) • H + ((1-2*t.val^2)*p t) • frame 0 c
  rw [two_smul,H,frame_scale,frame_scale,frame_scale]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,frame,reflect,mix,conj_c,map_ofNat] <;>
      first | ring1 | linear_combination (p t:ℂ) * c * hx

theorem reflect_split (p : Profile) :
    Z * (vertical p) * Z = vertical p ∧
      Z * horizontal p c * Z = - horizontal p c := by
  constructor
  · ext1 t
    change Z t * (p t • frame c 0) * Z t = p t • frame c 0
    rw [mul_smul_comm,smul_mul_assoc,Z_frame,neg_zero]
  ext1 t
  change Z t * (p t • frame 0 c) * Z t = -(p t • frame 0 c)
  rw [mul_smul_comm,smul_mul_assoc,Z_frame,← smul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frame]

def Drive (p : Profile) := Access closed (horizontal p c)

theorem drive_split {p : Profile} (h : Drive p) :
    Drive (weight*p) ∧ Access closed (vertical (envelope*p)) := by
  unfold Drive at *
  have hb := h.conjugate stable (admissible mirror) (admissible mirror) B_square
  rw [mix_identity] at hb
  have hz := hb.conjugate stable (admissible Z_word) (admissible Z_word) Z_square
  rw [mul_add,add_mul,(reflect_split _).1,(reflect_split _).2] at hz
  constructor
  · have he := (hb.add (hz.smul (-1)) stable).smul (1/2)
    convert he using 1
    module
  have he := (hb.add hz stable).smul (1/4)
  have hu : vertical ((2:ℕ) • (envelope*p)) = (2:ℝ) • vertical (envelope*p) := by
    ext1 t
    change ((2:ℕ) • (mix t*p t)) • H = (2:ℝ) • (mix t*p t) • H
    rw [two_smul,smul_smul,two_mul]
  rw [hu] at he
  convert he using 1
  module

end QGCT.Continuum
