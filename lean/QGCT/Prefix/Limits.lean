module

public import QGCT.Prefix.Cutoffs

/-!
# A noncommutation criterion for uniform polynomial time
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

open Filter
open scoped Topology

def machineFirst := limUnder atTop (fun n => limUnder atTop (fun b => chance D b n))
def lengthFirst := limUnder atTop (fun b => limUnder atTop (chance D b))

theorem constant_limit {f : ℕ → ℝ} {a : ℝ} (h : ∀ᶠ n in atTop, f n = a) :
    limUnder atTop f = a := by
  have he : (fun _ => a) =ᶠ[atTop] f := Filter.EventuallyEq.symm h
  exact (tendsto_const_nhds.congr' he).limUnder_eq

theorem limits_exist (b : ℕ) :
    ∃ a : ℝ, Tendsto (chance D b) atTop (𝓝 a) := by
  rcases dichotomy D b with h|h
  · exact ⟨1,tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h n).symm)⟩
  exact ⟨0,tendsto_const_nhds.congr' (EventuallyEq.symm h)⟩

theorem finite_first : machineFirst D = 1 := by
  apply constant_limit
  exact Eventually.of_forall fun n => constant_limit (machine_limit D n)

theorem uniform_first : lengthFirst D = if D.language ∈ P encBits then 1 else 0 := by
  unfold lengthFirst
  split
  · rename_i h
    apply constant_limit
    filter_upwards [eventually_all D h] with b hb
    exact constant_limit (Eventually.of_forall hb)
  rename_i h
  exact constant_limit (Eventually.of_forall fun b => constant_limit (eventually_none D h b))

theorem commute : machineFirst D = lengthFirst D ↔ D.language ∈ P encBits := by
  rw [finite_first,uniform_first]
  split <;> simp_all

theorem double_limit : YonedaAI.UniformGoal ↔
    ∃ d : Description, machineFirst d ≠ lengthFirst d := by
  rw [YonedaAI.uniform_detector 2 (by decide)]
  simp only [Pairing.detected_eq (by decide : 2 ≠ 0), ne_eq, commute]
end QGCT.Prefix
