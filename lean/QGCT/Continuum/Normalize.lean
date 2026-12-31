module

public import QGCT.Continuum.Perturb

/-!
# Radial normalization of perturbed control paths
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

open scoped Real

def radius (u v : ℂ) := √(‖u‖^2+‖v‖^2)

def normalize (u v : ℂ) := (radius u v)⁻¹ • frame u v

theorem norm_pos {u v : ℂ} (h : v ≠ 0 ∨ u = 1) : 0 < radius u v := by
  apply Real.sqrt_pos.mpr
  rcases h with h|rfl
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h))
  simp
  positivity

theorem norm_special {u v : ℂ} (h : 0 < radius u v) : Special (normalize u v) := by
  rw [normalize,frame_scale]
  apply frame_special
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg (inv_nonneg.mpr h.le),mul_pow,mul_pow,
    ← mul_add,inv_pow,← show radius u v ^ 2 = ‖u‖^2+‖v‖^2 by
      exact Real.sq_sqrt (by positivity),inv_mul_cancel₀ (by positivity)]

theorem norm_one_zero : normalize 1 0 = 1 := by simp [normalize,radius,frame_id]

theorem norm_safe {u v : ℂ} (h : v ≠ 0 ∨ (u = 1 ∧ v = 0)) :
    -1 < half (normalize u v) := by
  rcases h with h|⟨rfl,rfl⟩
  · have hp := norm_pos (u := u) (Or.inl h)
    have ha := norm_special hp
    have hn : normalize u v 0 1 ≠ 0 := by
      change (radius u v)⁻¹ • v ≠ 0
      exact smul_ne_zero (inv_ne_zero hp.ne') h
    have hc : ¬ Central (normalize u v) := by
      rintro (he|he) <;> apply hn <;> simp [he]
    nlinarith [strict ha hc]
  rw [norm_one_zero,half_one]
  norm_num

theorem norm_original {A : Spin} (h : Special A) :
    normalize (A 0 0) (A 0 1) = A := by
  rw [normalize,radius,h.unit,Real.sqrt_one,inv_one,one_smul,← h.shape]

def blend (p : Profile × Profile) (t : Site) :=
  (p.1 t:ℂ) + (p.2 t:ℂ)*Complex.I

variable {X : Board} {p : Profile × Profile}

theorem blend_continuous (q : Profile × Profile) : Continuous (blend q) := by
  unfold blend
  fun_prop

theorem safe (hx : Based X) (h : avoids p.1 p.2) (t : Site) :
    blend p t ≠ 0 ∨ X t 0 0 = 1 ∧ blend p t = 0 := by
  by_cases hn : blend p t = 0
  · refine Or.inr ⟨?_,hn⟩
    have he := congrArg Complex.re hn
    have hi := congrArg Complex.im hn
    simp [blend] at he hi
    rcases endpoints (h.2.2 t he hi) with rfl|rfl
    · simp [hx.2.1]
    simp [hx.2.2]
  exact Or.inl hn

theorem radius_positive (hx : Based X) (h : avoids p.1 p.2) (t : Site) :
    0 < radius (X t 0 0) (blend p t) :=
  norm_pos ((safe hx h t).imp_right And.left)

def adjust (hx : Based X) (h : avoids p.1 p.2) : Board :=
  ⟨fun t => normalize (X t 0 0) (blend p t),by
    have hv := blend_continuous p
    have hu := X.continuous.matrix_elem 0 0
    have hc := ((hu.norm.pow 2).add (hv.norm.pow 2)).sqrt
    exact (hc.inv₀ (fun t => (radius_positive hx h t).ne')).smul (frame_continuous hu hv)⟩

theorem adjust_mem (hx : Based X) (h : avoids p.1 p.2) : adjust hx h ∈ closed := by
  apply arc _ (fun t => norm_safe (safe hx h t))
  refine ⟨fun t => norm_special (radius_positive hx h t),?_,?_⟩
  · simpa [adjust,blend,h.1.1,h.2.1.1,hx.2.1] using norm_one_zero
  simpa [adjust,blend,h.1.2,h.2.1.2,hx.2.2] using norm_one_zero

end QGCT.Continuum
