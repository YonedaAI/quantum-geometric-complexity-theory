module

public import QGCT.Continuum.Coordinates

/-!
# Every based path avoiding the antipode is accessible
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

local instance : NormedAlgebra ℚ Spin := NormedAlgebra.restrictScalars ℚ ℝ Spin
local instance : NormedAlgebra ℚ Board := NormedAlgebra.restrictScalars ℚ ℝ Board

def Based (X : Board) := (∀ t, Special (X t)) ∧ X left = 1 ∧ X right = 1

theorem arc {X : Board} (hx : Based X) (h : ∀ t, -1 < half (X t)) : X ∈ closed := by
  let L : Board := ⟨fun t => logStep (X t),log_continuous h⟩
  let p : Profile := ⟨fun t => (L t 0 0).im / c.im,
    (Complex.continuous_im.comp (L.continuous.matrix_elem 0 0)).div_const _⟩
  let q : Profile := ⟨fun t => (L t 0 1).re,
    Complex.continuous_re.comp (L.continuous.matrix_elem 0 1)⟩
  let r : Profile := ⟨fun t => (L t 0 1).im,
    Complex.continuous_im.comp (L.continuous.matrix_elem 0 1)⟩
  have hp : ZeroEnds p := by simp [ZeroEnds,p,L,hx.2.1,hx.2.2,log_zero]
  have hq : ZeroEnds q := by simp [ZeroEnds,q,L,hx.2.1,hx.2.2,log_zero]
  have hr : ZeroEnds r := by simp [ZeroEnds,r,L,hx.2.1,hx.2.2,log_zero]
  have he : L = vertical p + horizontal q 1 + horizontal r Complex.I := by
    ext1 t
    exact decompose (hx.1 t)
  have ha : Access closed L := he.symm ▸
    (((verticals hp).add (horizontals hq 1) stable).add (horizontals hr Complex.I) stable)
  have hh : exp L = X := by
    ext1 t
    let φ : Board →+* Spin := {
      toFun := fun g => g t
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
    have hf : Continuous φ := continuous_eval_const t
    exact (NormedSpace.map_exp φ hf L).trans (exp_logStep (hx.1 t) (h t))
  have hu := ha 1
  rwa [one_smul,hh] at hu

end QGCT.Continuum
