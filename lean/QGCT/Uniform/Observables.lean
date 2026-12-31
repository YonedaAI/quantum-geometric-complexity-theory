module

public import QGCT.Uniform.Swap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# Diagonal measurements on the Hilbert space of words

The common dynamics exchanges the two words of every pair. Input
languages enter only as diagonal projections. Bounded real readings
in the unit interval give diagonal effects on the same space.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ENNReal ComplexConjugate
open Filter

namespace QGCT.Uniform

abbrev Hilbert := lp (fun _ : Word => ℂ) 2
abbrev Operator := Hilbert →L[ℂ] Hilbert

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

def exchange (e : Pairs) (v : Hilbert) : Hilbert :=
  ⟨fun x => v (swap e x),memℓp_gen ((swap e).summable_iff.mpr
    ((lp.memℓp v).summable two_pos))⟩

@[simp] theorem exchange_apply (e : Pairs) (v : Hilbert) (x : Word) :
    exchange e v x = v (swap e x) := rfl

theorem exchange_involutive (e : Pairs) : Function.Involutive (exchange e) :=
  fun _ => lp.ext (by funext; simp)

theorem exchange_norm (e : Pairs) (v : Hilbert) : ‖exchange e v‖ = ‖v‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos,lp.norm_eq_tsum_rpow two_pos]
  exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
    ((swap e).tsum_eq fun x => ‖v x‖ ^ (2 : ℝ≥0∞).toReal)

def dynamics (e : Pairs) : Hilbert ≃ₗᵢ[ℂ] Hilbert where
  toFun := exchange e
  invFun := exchange e
  left_inv := exchange_involutive e
  right_inv := exchange_involutive e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := exchange_norm e

def evolution (e : Pairs) : Operator := (dynamics e).toLinearIsometry.toContinuousLinearMap

@[simp] theorem evolution_apply (e : Pairs) (v : Hilbert) (x : Word) :
    evolution e v x = v (swap e x) := rfl

structure Reading where
  value : Word → ℝ
  lo : ∀ x, 0 ≤ value x
  hi : ∀ x, value x ≤ 1

namespace Reading

variable (f : Reading) (e : Pairs)

theorem norm_entry (x : Word) (c : ℂ) : ‖(f.value x:ℂ)*c‖ ≤ ‖c‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.lo _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.hi _)

def linear : Hilbert →ₗ[ℂ] Hilbert where
  toFun v := ⟨fun x => (f.value x:ℂ)*v x, (lp.memℓp v).mono' fun x => f.norm_entry x _⟩
  map_add' u v := lp.ext (funext fun x => mul_add _ (u x) (v x))
  map_smul' c v := lp.ext (funext fun x => mul_left_comm _ c (v x))

def observable : Operator :=
  f.linear.mkContinuous 1 (fun v => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun x => f.norm_entry x _))

@[simp] theorem observable_apply (v : Hilbert) (x : Word) :
    f.observable v x = f.value x * v x := rfl

def commutator : Operator :=
  (evolution e).comp f.observable - f.observable.comp (evolution e)

theorem at_word (v : Hilbert) (x : Word) :
    f.commutator e v x = ((f.value (swap e x) - f.value x : ℝ) : ℂ) * v (swap e x) := by
  rw [Complex.ofReal_sub,sub_mul]
  rfl

theorem difference_le (x y : Word) : |f.value x - f.value y| ≤ 1 := by
  have := f.lo x
  have := f.lo y
  have := f.hi x
  have := f.hi y
  apply abs_le.mpr
  constructor <;> linarith

theorem commutator_norm : ‖f.commutator e‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, ← exchange_norm e v]
  apply lp.norm_mono (by norm_num)
  intro x
  rw [at_word, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (f.difference_le _ _)

end Reading

open scoped Classical in
def detect (A : Set Word) : Reading where
  value x := if x ∈ A then 1 else 0
  lo x := by split <;> norm_num
  hi x := by split <;> norm_num

open scoped Classical in
theorem detect_value (A : Set Word) (x : Word) :
    (detect A).value x = if x ∈ A then 1 else 0 := rfl

theorem detect_idempotent (A : Set Word) :
    (detect A).observable.comp (detect A).observable = (detect A).observable := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext x
  by_cases h : x ∈ A <;> simp [detect_value,h]

end QGCT.Uniform
