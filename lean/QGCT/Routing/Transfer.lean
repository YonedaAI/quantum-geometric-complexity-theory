module

public import QGCT.Routing.Phases

/-!
# Local Frobenius rank for a polynomial verifier with shared circuit competitors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib Matrix FiniteField QGCT.Langlands.Arithmetic QGCT.GeometricComplexity
open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
variable {I J A : Type*} [Fintype I] [DecidableEq I]
    (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

open Cslib.Complexity

def corrections (e : J ↪ (A → Bool)) (F G : I → J) :=
  {r : ℕ | ∃ U : GL I ℂ, Joint k p e F G U ∧ (U.val - 1).rank = r}

theorem corrections_eq (e : (J × (Unit → Bool)) ↪ (A → Bool)) (P : BinaryPool Unit I J) :
    corrections k p e (P.source Set.univ) (P.target Set.univ) = ranks ℂ P Set.univ := by
  ext r
  simp only [corrections,ranks,Set.mem_ofPred_eq,joint_iff]

def code (X : Type*) [Fintype X] : X ↪ BitString (Nat.clog 2 (Fintype.card X)) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide : 1<2) _))

variable (D : Description) (m r : ℕ)

abbrev Rows := Switching.Row (bridge (channels (instanceChecks D m r)) finish)

abbrev Tags := Rows D m r × (Unit → Bool)

def arithRanks :=
  let P := net (instanceChecks D m r)
  corrections k p (code (Tags D m r)) (P.source Set.univ) (P.target Set.univ)

theorem arith_eq : arithRanks k p D m r = localRanks D m r ℂ :=
  corrections_eq k p (code (Tags D m r)) (net (instanceChecks D m r))

theorem arithmetic_minimum :
    IsLeast (arithRanks k p D m r) (background D m r +
      if Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (D.language.slice m)) ≤ r then 0 else 1) := by
  rw [arith_eq]
  exact minimum D m r ℂ

def Obstruction := ∃ d : Description, ∀ a t : ℕ, ∃ n ≥ t,
    IsLeast (arithRanks k p d n (n^a)) (background d n (n^a) + 1)

theorem transfer : YonedaAI.StrongerGoal ↔ Obstruction k p := by
  rw [Centered.probe_transfer 2 (by decide)]
  unfold Centered.ProbeGap Centered.Outruns Obstruction
  simp only [arith_eq,detector _ _ _ _ (by decide : 2 ≠ 0)]

theorem sufficient (h : Obstruction k p) : YonedaAI.UniformGoal :=
  YonedaAI.sufficient (YonedaAI.nonuniform_contract.mp ((transfer k p).mpr h))
end QGCT.Routing
