module

public import QGCT.Prefix.Euler
public import QGCT.Interference.Single

/-!
# One fixed phase for all uniform and nonuniform experiments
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

open Interference Langlands.Arithmetic
def reading := probability Set.univ (network D c m) start finish

theorem read_positive : 0 < reading D c m ↔ Fits D c m := by
  rw [reading,Interference.positive_iff,decision]

theorem read_zero : reading D c m = 0 ↔ ¬Fits D c m := by
  rw [reading,Interference.zero_iff,decision]

theorem single : YonedaAI.UniformGoal ↔ ∀ c, ∃ m, reading sat c m = 0 := by
  rw [fixed_test]
  simp only [Prefix.zero_iff,read_zero]

theorem local_light (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {P : Place k} (h : Odd (degree P)) :
    0 < reading D c m ↔ matchesPlace D c m k p P := by
  rw [read_positive,place_match _ _ _ _ _ h]

theorem budget (r : ℕ) :
    0 < probability Set.univ (testNet D m r) start finish ↔
    Cslib.Circuits.complexity interpretation (Cslib.Circuits.single (D.language.slice m)) ≤ r := by
  rw [Interference.positive_iff,circuit_iff]

def unreachable (L : Description) := ∀ a t : ℕ, ∃ m ≥ t,
  probability Set.univ (testNet L m (m^a)) start finish = 0

theorem circuit_form : YonedaAI.StrongerGoal ↔ unreachable sat := by
  rw [circuit_sat]
  unfold Centered.Outruns unreachable
  simp only [Centered.probe_singleton,Interference.zero_iff,circuit_iff,not_le]
end QGCT.Prefix
