module

public import QGCT.Cycles.Pivotal
public import QGCT.Cycles.CircuitSize
public import Mathlib.Algebra.Field.ULift

/-!
# Compact row labels for every monotone gate system

Both the degree of the permutation and the number of static class names
are bounded by the linear row count. No change in the field or in the
visible subset requires a new labeling.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Closure

variable {V P : Type*}

open Marking
universe u

variable [Fintype V] [Fintype P]

theorem Gates.normal_price (C : Gates α V P) :
    ∃ E : Form α (Fin C.retainedCount), ∀ (K : Type u) [Field K],
      Realizes K E.pool C.reducedBase C.accepts := by
  obtain ⟨M,hM⟩ := C.linear_price.{u}
  obtain ⟨E,he⟩ := normalized (hM (ULift.{u} ℚ) Set.univ).1
  refine ⟨E,fun K _ S => ?_⟩
  rw [same_ranks (he S)]
  exact hM K S

theorem Gates.reducedBase_bound (C : Gates α V P) :
    C.reducedBase ≤ C.retainedCount := by
  unfold reducedBase retainedCount
  omega

end Closure

end Switching

end QGCT.Cycles
