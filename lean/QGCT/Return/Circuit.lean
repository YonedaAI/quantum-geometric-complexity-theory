module

public import QGCT.Return.Simultaneous

/-!
# Unified gate-budget transfer for the decision bit of a fixed verifier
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

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Routing
variable {E : Type*} [PseudoMetricSpace E]
variable (V : Description) (m r : ℕ)

abbrev testNet := channels (instanceChecks V m r)

/-- One ordinary wire of the same program must satisfy all local checks. -/
theorem circuit_iff :
    finish ∈ reach Set.univ (testNet V m r) {start} ↔
      complexity interpretation (single (V.language.slice m)) ≤ r :=
  (validity _).trans (accepted V m r)

theorem unified (x y : E) {q : ℕ} (hq : q ≠ 0) :
    let D := testNet V m r
    let ok := complexity interpretation (single ((Pairing.detected q V).slice m)) ≤ r
    Outcomes k p D start finish x y ok ∧
      ∃ σ : Equiv.Perm (Sites D finish), Wins k p D start finish x y ok (basisPerm ℂ σ) := by
  dsimp only
  rw [Pairing.detected_eq hq,← circuit_iff]
  exact ⟨measurements ..,wins ..⟩

def PriceGap (x y : E) := ∃ d : Description, ∀ a t : ℕ, ∃ n ≥ t,
  0 ∉ Costs ℂ (testNet d n (n^a)) start finish Set.univ x y

theorem price_transfer {x y : E} (hd : 0 < dist x y) :
    YonedaAI.StrongerGoal ↔ PriceGap x y := by
  rw [Centered.probe_transfer 2 (by decide)]
  unfold Centered.ProbeGap Centered.Outruns PriceGap
  simp only [Centered.probe_singleton,Pairing.detected_eq (by decide : 2 ≠ 0),
    free_iff _ _ _ _ _ hd,circuit_iff,not_le]
end QGCT.Return
