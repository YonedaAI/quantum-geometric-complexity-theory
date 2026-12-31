module

public import QGCT.Control.Closure

/-!
# A one-step angle bound for transition amplitudes
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion

namespace QGCT.Control

open Real

def Near (A : Spin) (a : ℝ) : Prop := ‖A 0 0‖ ≤ sin a ∨ ‖A 1 0‖ ≤ sin a

def Mixed (A : Spin) : Prop := 1/2 ≤ ‖A 0 0‖ ∧ 1/2 ≤ ‖A 1 0‖

variable {A : Spin} {a t : ℝ}

theorem initial (h : Aᴴ * A = 1) : ‖A 0 0‖^2 + ‖A 1 0‖^2 = 1 := by
  have he := congrArg (fun M : Spin => M 0 0) h
  simp only [Matrix.mul_apply,Fin.sum_univ_two,conjTranspose_apply,Complex.star_def,
    Complex.conj_mul',Matrix.one_apply_eq] at he
  exact_mod_cast he

theorem slope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : x^2+y^2=1)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 1) (hb : a + arcsin t ≤ π/2) (he : x ≤ sin a) :
    √(1-t^2) * x + t*y ≤ sin (a + arcsin t) := by
  have hd := arcsin_nonneg.mpr ht
  have hm := arcsin_le_arcsin he
  rw [arcsin_sin (by linarith [pi_pos]) (by linarith)] at hm
  have hl := arcsin_nonneg.mpr hx
  have hq := sin_le_sin_of_le_of_le_pi_div_two (x := arcsin x + arcsin t)
    (by linarith [pi_pos]) hb (by linarith)
  have hh : cos (arcsin x) = y := by
    rw [cos_arcsin,show 1-x^2=y^2 by linarith,sqrt_sq hy]
  rw [sin_add,sin_arcsin (by linarith) (by nlinarith [sq_nonneg y]),hh,
    sin_arcsin (by linarith) hu,cos_arcsin] at hq
  linarith

theorem Near.turn (h : Near A a) : Near (tick * A) a := by
  have hh : ‖phase‖ = 1 := Complex.norm_eq_one_of_pow_eq_one sixth (by decide)
  unfold Near
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  simpa [Near,tick,norm_mul,hh] using h

theorem Near.advance (h : Near A a) (hu : Aᴴ * A = 1) (ha : 0 ≤ a)
    (ht : 0 ≤ t) (hl : t ≤ 1) (hb : a + arcsin t ≤ π/2) :
    Near (reflect t * A) (a + arcsin t) := by
  have hp := initial hu
  rcases h with he|he
  · right
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    have hh := slope (norm_nonneg _) (norm_nonneg _) hp ha ht hl hb he
    apply (norm_add_le _ _).trans
    simpa only [reflect,of_apply,cons_val_zero,cons_val_one,norm_mul,norm_neg,
      Complex.norm_of_nonneg ht,Complex.norm_of_nonneg (sqrt_nonneg _)] using hh
  left
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  rw [add_comm] at hp
  have hh := slope (norm_nonneg _) (norm_nonneg _) hp ha ht hl hb he
  apply (norm_add_le _ _).trans
  rw [add_comm]
  simpa only [reflect,of_apply,cons_val_zero,cons_val_one,norm_mul,
    Complex.norm_of_nonneg ht,Complex.norm_of_nonneg (sqrt_nonneg _)] using hh

end QGCT.Control
