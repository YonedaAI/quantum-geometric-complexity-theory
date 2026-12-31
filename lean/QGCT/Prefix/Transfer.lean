module

public import QGCT.Prefix.Machines

/-!
# Uniform time and the order of the machine and input cutoffs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open QGCT.GeometricComplexity
variable {E : Type*} [PseudoMetricSpace E]

theorem simultaneous (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (x y : E) :
    let N := network D c m
    Outcomes k p N start finish x y (Fits D c m) ∧
      ∃ σ : Equiv.Perm (Sites N finish), Wins k p N start finish x y (Fits D c m) (basisPerm ℂ σ) := by
  dsimp only
  rw [← decision]
  exact ⟨measurements ..,wins ..⟩

def PriceGap (x y : E) := ∃ d : Description, ∀ b, ∃ n,
  0 ∉ Costs ℂ (network d b n) start finish Set.univ x y

theorem price_transfer {x y : E} (hd : 0 < dist x y) :
    YonedaAI.UniformGoal ↔ PriceGap x y := by
  rw [uniform]
  unfold PriceGap
  simp only [free_iff _ _ _ _ _ hd,decision]

def chance := sSup (probabilities (network D c m) start finish Set.univ)

theorem chance_eq : chance D c m = if Fits D c m then 1 else 0 := by
  have h := best_state (network D c m) start finish Set.univ
  simpa only [chance,decision] using h.csSup_eq

theorem zero_iff : chance D c m = 0 ↔ ¬ Fits D c m := by
  rw [chance_eq]
  split <;> simp_all

theorem one_iff : chance D c m = 1 ↔ Fits D c m := by
  rw [chance_eq]
  split <;> simp_all

def ZeroTest := ∃ d : Description, ∀ b, ∃ n, chance d b n = 0

theorem transfer : YonedaAI.UniformGoal ↔ ZeroTest := by
  rw [uniform]
  unfold ZeroTest
  simp only [zero_iff]
end QGCT.Prefix
