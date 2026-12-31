module

public import QGCT.Tomography.Compression
public import QGCT.Spectral.State
public import QGCT.Rotor.Fiber

/-!
# One experimental device for a countable family of reflection pairs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Uniform QGCT.Uniform.Level QGCT.Comparison
open QGCT.Tomography QGCT.Rotor

namespace QGCT.Interferometer

open scoped ENNReal

variable (z : Word → Circle)

def twist : Word → Circle
  | [] => 1
  | false::w => (z w)⁻¹
  | true::w => z w

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def phase (v : Hilbert) : Hilbert :=
  ⟨fun x => (twist z x : ℂ) * v x,by
    apply memℓp_gen
    simpa only [norm_mul,Circle.norm_coe,one_mul] using
      (show Summable fun x => ‖v x‖ ^ (2 : ℝ≥0∞).toReal from
        (lp.memℓp v).summable two_pos)⟩

theorem phase_apply (v : Hilbert) (x : Word) : phase z v x = (twist z x : ℂ) * v x := rfl

def modulation : Hilbert →ₗᵢ[ℂ] Hilbert where
  toFun := phase z
  map_add' v w := lp.ext (by funext x; simp [phase_apply,mul_add])
  map_smul' a v := lp.ext (by funext x; simp [phase_apply,mul_left_comm])
  norm_map' v := by
    change ‖phase z v‖ = ‖v‖
    rw [lp.norm_eq_tsum_rpow two_pos,lp.norm_eq_tsum_rpow two_pos]
    simp only [phase_apply,norm_mul,Circle.norm_coe,one_mul]

theorem reflected (b : Bool) (v : Hilbert) (x : Word) :
    ((modulation (if b then z else 1)).comp (dynamics ports).toLinearIsometry) v x =
      (twist (if b then z else 1) x : ℂ) * v (swap ports x) := rfl

theorem reciprocal (x : Word) :
    (twist z x : ℂ) * twist z (swap ports x) = 1 := by
  suffices twist z x * twist z (swap ports x) = 1 by
    rw [← Circle.coe_mul,this,Circle.coe_one]
  cases x with
  | nil => simp [twist]
  | cons b w => cases b <;> simp [Comparison.flip,twist]

def device : Experiment Hilbert where
  op b := (modulation (if b then z else 1)).comp (dynamics ports).toLinearIsometry
  twice b v := by
    apply lp.ext
    funext x
    rw [reflected,reflected,swap_twice,← mul_assoc,reciprocal,one_mul]

theorem apply_false (v : Hilbert) (x : Word) :
    (device z).op false v x = v (swap ports x) := by
  rw [device,reflected]
  cases x with
  | nil => simp [twist]
  | cons b w => cases b <;> simp [twist]

theorem apply_true (v : Hilbert) (x : Word) :
    (device z).op true v x = (twist z x : ℂ) * v (swap ports x) := rfl

def input (_ : Unit) : Hilbert := Comparison.state

def signal := table (device z) input

end QGCT.Interferometer
