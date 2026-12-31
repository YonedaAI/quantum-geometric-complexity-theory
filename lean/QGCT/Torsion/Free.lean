module

public import QGCT.Torsion.Product

/-!
# The free-product side of the dichotomy

No transcendence assumption is needed. It is enough that six times
the diagonal entry is not an algebraic integer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

open Monoid
open scoped Pointwise

variable {t : ℝ} (h : |t| < 1)

theorem faithful (hi : ¬ IsIntegral ℤ (6 * (t : ℂ))) :
    Function.Injective (presentation h) := by
  obtain ⟨V,hV⟩ := separate hi
  apply CoprodI.lift_injective_of_ping_pong (cyclic h) _ (side V t) (nonempty h V)
  · intro i j hij
    rw [Function.onFun,Set.disjoint_left]
    cases i <;> cases j
    · exact (hij rfl).elim
    · intro v ha hb
      simp only [side,Bool.false_eq_true,ite_true,ite_false,Set.mem_ofPred_eq] at ha hb
      exact lt_asymm ha hb
    · intro v ha hb
      simp only [side,Bool.false_eq_true,ite_true,ite_false,Set.mem_ofPred_eq] at ha hb
      exact lt_asymm ha hb
    exact (hij rfl).elim
  · intro i j hij m hm
    rw [Set.smul_set_subset_iff]
    have hh := index_bounds i m hm
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact fun _ hx => turn V hV hh.1 hh.2 hx
    · change 0 < m.toAdd.val ∧ m.toAdd.val < 2 at hh
      intro v hv
      change R h ^ m.toAdd.val • v ∈ _
      rw [show m.toAdd.val = 1 by omega,pow_one]
      exact flip h V hv
    exact (hij rfl).elim
  right
  refine ⟨false,?_⟩
  rw [Cardinal.mk_fintype]
  norm_num [Factor,period]

theorem free (hi : ¬ IsIntegral ℤ (6 * (t : ℂ))) :
    Nonempty (Product ≃* group U (R h)) := by
  rw [← presentation_range]
  exact ⟨MonoidHom.ofInjective (faithful h hi)⟩

end QGCT.Torsion
