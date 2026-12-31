module

public import QGCT.Prefix.CNF
public import QGCT.Centered.Decision
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable
public import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure

/-!
# One fixed binary SAT verifier for both obstructions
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

open Cslib.Logic.PL Turing.MultiTapeTM
def target : Set (List Bool) := cnfDecoder.decode ⁻¹' SAT
theorem complete : NPComplete encBits target := CookLevin.SAT_npComplete.preimage_decode cnfDecoder
def sat : Description := concrete

theorem sat_language : sat.language = target := concrete_eq
theorem sat_length : sat.length = Polynomial.X := rfl
theorem sat_check (x w : List Bool) :
    sat.check (x,w) = SAT.verifier (cnfDecoder.decode x,w) := rfl

theorem uniform_sat : YonedaAI.UniformGoal ↔ sat.language ∉ P encBits := by
  rw [sat_language]
  unfold YonedaAI.UniformGoal
  exact ⟨fun h he => h (complete.P_eq_NP_of_mem_P he encBits), fun h he => h (by rw [he];exact complete.1)⟩
theorem fixed_limit : YonedaAI.UniformGoal ↔ machineFirst sat ≠ lengthFirst sat := by
  rw [uniform_sat,ne_eq,commute]
theorem fixed_test : YonedaAI.UniformGoal ↔ ∀ b, ∃ n, chance sat b n = 0 := by
  rw [uniform_sat,polynomial]
  simp only [zero_iff,not_exists,not_forall]
theorem nonuniform_sat : YonedaAI.StrongerGoal ↔ sat.language ∉ PPolyOn encBits := by
  rw [sat_language]
  unfold YonedaAI.StrongerGoal
  exact ⟨fun h he => h (fun _ hL => (complete.2.reduce hL).mem_PPolyOn he),fun h he => h (he complete.1)⟩
theorem circuit_sat : YonedaAI.StrongerGoal ↔ Centered.Outruns sat.language := by
  rw [nonuniform_sat,Centered.outruns_iff,← Centered.polynomial_catalog]
theorem fixed_price {E : Type*} [PseudoMetricSpace E] {x y : E} (hd : 0 < dist x y) :
    YonedaAI.UniformGoal ↔ ∀ b, ∃ n,
      0 ∉ Costs ℂ (network sat b n) start finish Set.univ x y := by
  rw [fixed_test]
  simp only [free_iff _ _ _ _ _ hd,decision,zero_iff]
end QGCT.Prefix
