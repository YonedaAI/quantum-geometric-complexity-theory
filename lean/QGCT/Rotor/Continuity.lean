module

public import QGCT.Rotor.Replay
public import QGCT.Rotor.Density

/-!
# Passing all matrix bounds from a dense set of angles
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset

namespace QGCT.Rotor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {I O D : Type*}

theorem spin_continuous {a : Circle → Circle} (ha : Continuous a)
    {v : Circle → Plane} (hv : Continuous v) :
    Continuous (fun z => spin (a z) (v z)) := by
  have h₀ := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).comp hv
  have h₁ := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).comp hv
  have hc : Continuous (fun z => (a z : ℂ)) := continuous_subtypeVal.comp ha
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (Complex.continuous_conj.comp hc).mul h₁
  exact hc.mul h₀

theorem run_continuous (x : Plane) (w : List Bool) :
    Continuous (fun z => run (fiber z) x w) := by
  induction w with
  | nil => exact continuous_const
  | cons b w ih =>
    rw [show (fun z => run (fiber z) x (b::w)) =
      (fun z => spin (if b then z else 1) (run (fiber z) x w)) from rfl]
    exact spin_continuous (by cases b <;> simp <;> fun_prop) ih

theorem row_continuous (v : I → Plane) (l : List (Term I)) :
    Continuous (fun z => row (fiber z) v l) := by
  induction l with
  | nil => exact continuous_const
  | cons t l ih => exact ((continuous_const (y := t.scalar)).smul (run_continuous (v t.source) t.letters)).add ih

variable [Fintype I] [Fintype O]

theorem transfer_dense {a : D → Circle} (ha : DenseRange a) {p : Test I O} {C : ℝ}
    (h : ∀ i, Bounds (fiber (a i)) p C) : CircleBound p C := by
  intro z v
  have hf : Continuous (fun z => energy (act (fiber z) p v)) :=
    continuous_finsetSum _ fun j _ => (row_continuous v (p j)).norm.pow 2
  exact ha.induction_on (p := fun w => energy (act (fiber w) p v) ≤ C * energy v) z
    (isClosed_le hf continuous_const) (fun i => h i v)

theorem rotation_universal {p : Test I O} {C : ℝ}
    (h : ∀ n, Bounds (fiber (point n)) p C) (A : Experiment E) : Bounds A p C :=
  universal A (transfer_dense dense h)

end QGCT.Rotor
