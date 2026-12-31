module

public import QGCT.Pulse.Recurrence
public import QGCT.Control.Pulse
public import QGCT.Continuum.Frames

/-!
# One pulse train controls every finite rotation pattern with bounded waiting times
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*} [Fintype ι]

open QGCT.Control QGCT.Torsion Real
open scoped Matrix.Norms.L2Operator

def phase (a : ℝ) := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm (Circle.exp a)

@[simp] theorem clock (a : ℝ) : (phase a).toCircle = Circle.exp a := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero,phase,Homeomorph.apply_symm_apply]

def rotation (x : UnitAddCircle) : Spin :=
  frame ((x.toCircle:ℂ).re : ℂ) ((x.toCircle:ℂ).im : ℂ)

theorem cont : Continuous rotation := by
  have hc : Continuous (fun x : UnitAddCircle => (x.toCircle:ℂ)) :=
    continuous_subtypeVal.comp AddCircle.continuous_toCircle
  exact Continuum.frame_continuous
    (Complex.continuous_ofReal.comp hc.re) (Complex.continuous_ofReal.comp hc.im)

theorem realize (a : ℝ) : rotation (phase a) = tilt a := by
  rw [rotation,clock,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  rfl

theorem pulses {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    rotation (k • phase (arccos t)) = run t (pulse k) := by
  rw [pulse_run hl hu,← arccos_eq_pi_div_two_sub_arcsin,rotation,AddCircle.toCircle_nsmul,
    clock,← Circle.exp_natCast_mul,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

def clockBank (t : ι → ℝ) : UnitAddTorus ι := fun i => phase (arccos (t i))

theorem advances {t : ι → ℝ} (hl : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (hi : AlgebraicIndependent ℚ t) : Aperiodic (clockBank t) := by
  apply phase_criterion
  have he (j : ι) : ((clockBank t j).toCircle : ℂ).re = t j := by
    rw [clockBank,clock,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,cos_arccos _ (hu j)]
    linarith [hl j]
  simpa only [he] using hi

theorem joint {t : ι → ℝ} (hl : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ 1)
    (hi : AlgebraicIndependent ℚ t) (a : ι → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, ∃ n ∈ Icc k (k+N), ∀ i, ‖run (t i) (pulse n) - tilt (a i)‖ < ε := by
  let S := ⋂ i, {x : UnitAddTorus ι | ‖rotation (x i) - tilt (a i)‖ < ε}
  have ho : IsOpen S := isOpen_iInter_of_finite fun i =>
    isOpen_lt (((cont.comp (continuous_apply i)).sub continuous_const).norm) continuous_const
  have hs : S.Nonempty := ⟨fun i => phase (a i), Set.mem_iInter.mpr fun i => by
    change ‖rotation (phase (a i)) - tilt (a i)‖ < ε
    rwa [realize,sub_self,norm_zero]⟩
  obtain ⟨N,hN⟩ := syndetic (advances hl hu hi) ho hs
  refine ⟨N,fun k => ?_⟩
  obtain ⟨n,hn,h⟩ := hN k
  refine ⟨n,hn,fun i => ?_⟩
  rw [← pulses (hl i) (hu i)]
  exact Set.mem_iInter.mp h i

end QGCT.Pulse
