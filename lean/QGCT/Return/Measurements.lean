module

public import QGCT.Return.Galois

/-!
# A common optimum for arithmetic rank, Born readout and Euclidean network cost
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Cslib Matrix QGCT.GeometricComplexity
open FiniteField QGCT.Langlands.Arithmetic QGCT.Cycles QGCT.Cycles.Switching
variable {X α : Type*} [Fintype X] [DecidableEq X]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

open QGCT.TensorPricing
variable {E : Type*} [PseudoMetricSpace E] (D : Network Unit X) (s z : X)

abbrev LabelsFor := Sites D z × (Unit → Bool)

def compatible (U : GL (Sites D z) ℂ) :=
  let P := program D s z
  Routing.Joint k p (Routing.code (LabelsFor D z))
    (P.source Set.univ) (P.target Set.univ) U

theorem compatible_iff (U : GL (Sites D z) ℂ) :
    compatible k p D s z U ↔ Respects D s z Set.univ U :=
  Routing.joint_iff k p _ _ _ _

def ranksOf :=
  {v : ℕ | ∃ U : GL (Sites D z) ℂ, compatible k p D s z U ∧ (U.val-1).rank = v}

theorem ranks_eq : ranksOf k p D s z = ranks ℂ (program D s z) Set.univ := by
  ext v
  simp only [ranksOf,compatible_iff,Respects,ranks,Set.mem_ofPred_eq]

/-- All measurements use the same label constraints. The cost is optimized
over arbitrary free internal vertices and edges. -/
structure Outcomes (x y : E) (ok : Prop) : Prop where
  correction : IsLeast (ranksOf k p D s z) (base D + if ok then 0 else 1)
  excess : IsLeast (TurnRanks ℂ D s z Set.univ) (if ok then 0 else lap D z)
  born : IsGreatest (probabilities D s z Set.univ) (if ok then 1 else 0)
  price : IsLeast (Costs ℂ D s z Set.univ x y) (if ok then 0 else dist x y * bits (lap D z))
  frobenius : IsGreatest (spectral k p D s z Set.univ)
      ((Fintype.card k:ℝ) * ((Fintype.card (Sites D z):ℝ) -
       2*((if ok then 0 else lap D z : ℕ):ℝ)))

theorem measurements (x y : E) :
    Outcomes k p D s z x y (z ∈ reach Set.univ D {s}) := by
  refine ⟨?_,turn_minimum ..,best_state ..,physical_minimum ..,spectral_maximum ..⟩
  rw [ranks_eq]
  exact bridge_minimum ..
end QGCT.Return
