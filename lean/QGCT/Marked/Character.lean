module

public import QGCT.Marked.Reflection
public import QGCT.Langlands.ArithmeticCharacter

/-!
# Two finite-order conjugacy classes

For fixed dimension the involution associated to a normalized state has
one conjugacy class. The clock is identical for all states.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Langlands.Arithmetic

variable {W : Type*} [Fintype W] [DecidableEq W] {v w : W → ℂ} {n : ℕ}

def mirror (hv : star v ⬝ᵥ v = 1) : GL W ℂ :=
  Units.ofPowEqOne _ 2 (reflection_two hv) (by decide)

def tick (hn : 0 < n) : GL (Modes n) ℂ :=
  Units.ofPowEqOne _ _ (returns hn) hn.ne'

theorem mirror_two (hv : star v ⬝ᵥ v = 1) : mirror hv ^ 2 = 1 := Units.pow_ofPowEqOne _ _

theorem tick_return (hn : 0 < n) : tick hn ^ n = 1 := Units.pow_ofPowEqOne _ _

theorem mirror_similar (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1) :
    IsConj (mirror hv) (mirror hw) := by
  rw [isConj_iff_traces (by decide : 2 ≠ (0:ℕ)) (mirror_two hv) (mirror_two hw)]
  intro j hj
  interval_cases j
  · simp
  · rw [pow_one,pow_one]
    exact (reflection_trace hv).trans (reflection_trace hw).symm

theorem mirror_return (hv : star v ⬝ᵥ v = 1) (d : ℕ) : mirror hv ^ (2*d) = 1 := by
  rw [pow_mul,mirror_two hv,one_pow]

theorem read (hv : star v ⬝ᵥ v = 1) (A : GL W ℂ) (t : ℕ) :
    joint (mirror hv).val (A ^ t).val = value v (A.val ^ t) := by
  rw [Units.val_pow_eq_pow_val]
  exact joint_eq _ _

end QGCT.Marked
