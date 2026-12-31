module

public import QGCT.Prefix.Width
public import QGCT.Return.Minimum

/-!
# One closed point or an arbitrary cofinite set for every test on the same SAT verifier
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

open Langlands.Arithmetic Filter
variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

def matchesPlace (P : Place k) :=
  AtPlace k p (network D c m) start finish Set.univ P

theorem place_match {P : Place k} (h : Odd (degree P)) :
    matchesPlace D c m k p P ↔ Fits D c m := by
  rw [matchesPlace,local_test,decision,or_iff_right (detects_odd _ h)]

theorem odd_test {P : Place k} (h : Odd (degree P)) :
    YonedaAI.UniformGoal ↔ ∀ b, ∃ n, ¬ matchesPlace sat b n k p P := by
  rw [fixed_test]
  simp only [place_match _ _ _ _ _ h,zero_iff]

theorem cofinite_test : YonedaAI.UniformGoal ↔
    ∀ b, ∃ n, ¬ (∀ᶠ P : Place k in cofinite, matchesPlace sat b n k p P) := by
  rw [fixed_test]
  simp only [matchesPlace,pointwise,almost_iff,decision,zero_iff]

def indicator (P : Place k) : ℝ := if matchesPlace D c m k p P then 1 else 0

theorem readout {P : Place k} (h : Odd (degree P)) :
    indicator D c m k p P = chance D c m := by
  simp only [indicator,place_match _ _ _ _ _ h,chance_eq]

def localPanel (P : Place k) (n : ℕ) : Panel n :=
  .of fun i j => indicator D i.val j.val k p P

theorem panel_eq {P : Place k} (h : Odd (degree P)) (n : ℕ) :
    localPanel D k p P n = grid D n n ℝ := by
  ext i j
  exact (readout D i.val j.val k p h).trans (grid_real D n n i j).symm

theorem euler_rank {P : Place k} (h : Odd (degree P)) :
    YonedaAI.UniformGoal ↔ Tendsto (fun n => (localPanel sat k p P n).rank) atTop atTop := by
  simpa only [panel_eq _ k p h] using sat_rank ℝ

open QGCT.TensorPricing
theorem euler_cost {P : Place k} (h : Odd (degree P)) {E : Type*} [PseudoMetricSpace E]
    {x y : E} (hd : 0 < dist x y) {ε : ℝ} (e : 0 ≤ ε) :
    (∀ a : ℝ, ∀ᶠ n in atTop, ∀ A : Panel n, Accurate ε (localPanel sat k p P n) A →
      ∀ r ∈ networkPrices x y A, a ≤ r) ↔ YonedaAI.UniformGoal ∧ ε < 1/2 := by
  simp only [panel_eq _ k p h]
  exact networks hd e
end QGCT.Prefix
