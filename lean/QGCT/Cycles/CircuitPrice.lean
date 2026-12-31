module

public import QGCT.Cycles.BinaryCircuit

/-!
# Uniform binary-mark prices for binary monotone circuits

All gates, including inputs, count once. The construction is independent
of the field, the visible wire set and the fanout of the gates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Binary

variable {V : Type*}

open Closure

namespace Circuit

variable [Fintype V] (D : Circuit α V)

theorem edge_bound : Fintype.card D.Edges ≤ 2*Fintype.card V := by
  have h : Fintype.card D.Edges ≤ Fintype.card (V × Bool) :=
    Fintype.card_subtype_le _
  simpa [mul_comm] using h

abbrev Rows := D.gates.rows

def pool := D.gates.labels

def base := baseline (Fintype.card V) (Fintype.card D.Edges)

theorem row_bound : Fintype.card D.Rows ≤ 24*(Fintype.card V+1)^3 := by
  change Fintype.card D.gates.rows ≤ _
  rw [Gates.row_count]
  exact binary_size_bound _ _ D.edge_bound

/-- The same binary pool realizes all evaluations as rank minima over
arbitrary fields. The baseline depends only on the numbers of vertices
and active hyperedges. -/
theorem exact_price (K : Type*) [Field K] (S : Set α) :
    IsLeast (ranks K D.pool S) (D.base + if D.accepts S then 1 else 0) := by
  have h := D.gates.rank_min K S
  unfold pool base accepts eval
  unfold Gates.cost Gates.accepts at h
  convert! h using 2

theorem polynomial_price (K : Type*) [Field K] :
    Fintype.card D.Rows ≤ 24*(Fintype.card V+1)^3 ∧
    ∀ S : Set α, IsLeast (ranks K D.pool S)
      (D.base + if D.accepts S then 1 else 0) :=
  ⟨D.row_bound,D.exact_price K⟩

theorem empty_price (h : ¬D.accepts ∅) (K : Type*) [Field K] :
    IsLeast (ranks K D.pool ∅) D.base := by
  simpa only [ite_eq_right h,add_zero] using D.exact_price K ∅

end Circuit

end Binary

end Switching

end QGCT.Cycles
