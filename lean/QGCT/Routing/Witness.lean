module

public import QGCT.Routing.Correctness
public import QGCT.Routing.Addresses
public import QGCT.Centered.Decision

/-!
# A minimum over all invertible maps from verifier-local labels alone
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

open Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean

variable (D : Description) (m r : ℕ)

def instanceChecks := checks D (value : Choice m r → BooleanFunction m)

theorem accepted :
    Valid (instanceChecks D m r) ↔ complexity interpretation (single (D.language.slice m)) ≤ r := by
  rw [← accessible]
  exact exists_congr (correct D (value : Choice m r → BooleanFunction m))

def background := costBase (Fintype.card (Choice m r)) (Fintype.card (Example D m))
  (Fintype.card (BitString (D.length.eval m)))

def localRanks (K : Type*) [Field K] := ranks K (net (instanceChecks D m r)) Set.univ

theorem minimum (K : Type*) [Field K] :
    IsLeast (localRanks D m r K)
      (background D m r +
      if complexity interpretation (single (D.language.slice m)) ≤ r then 0 else 1) := by
  have he := net_minimum (instanceChecks D m r) K
  simpa only [accepted,localRanks,background] using he

theorem one_more (K : Type*) [Field K] :
    IsLeast (localRanks D m r K) (background D m r + 1) ↔
      r < complexity interpretation (single (D.language.slice m)) := by
  have he := minimum D m r K
  split at he
  · constructor
    · intro h
      have heq := h.unique he
      omega
    omega
  exact iff_of_true he (by omega)

theorem attainment (K : Type*) [Field K] :
    background D m r ∈ localRanks D m r K ↔
      complexity interpretation (single (D.language.slice m)) ≤ r := by
  have he := minimum D m r K
  split at he
  · exact iff_of_true he.1 (by assumption)
  exact iff_of_false (fun h => by have := he.2 h; omega) (by assumption)

theorem detector (K : Type*) [Field K] {q : ℕ} (hq : q ≠ 0) :
    IsLeast (localRanks D m r K) (background D m r + 1) ↔
      Centered.probe r {(Pairing.detected q D).slice m} = Centered.floorRank m r + 1 := by
  rw [one_more,Centered.probe_singleton,Pairing.detected_eq hq]
end QGCT.Routing
