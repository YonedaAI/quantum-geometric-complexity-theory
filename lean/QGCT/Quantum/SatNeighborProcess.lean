module

public import QGCT.Quantum.SatNeighborPair

/-!
# Publicly controlled quantum processes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatNeighbor

variable {X A Z : Type*} [Fintype A] [Fintype Z]

/-- All components may depend on the public instance. The model explicitly
charges every channel of dependence. The target and work registers may be
entangled throughout. No factorization of the test is imposed. -/
structure Process (X A Z : Type*) [Fintype A] [Fintype Z] where
  start : X → QuerySpace A Z
  unit : ∀ x, ‖start x‖ = 1
  oracle : ℕ → X → A → Bool
  layer : ℕ → X → QuerySpace A Z ≃ₗᵢ[ℂ] QuerySpace A Z
  test : X → Module.End ℂ (QuerySpace A Z)
  effect : ∀ x, IsEffect (test x)

namespace Process

variable (D : Process X A Z)

/-- The state before the next query. -/
def state : ℕ → X → QuerySpace A Z
  | 0, x => D.start x
  | t+1, x => D.layer t x (bitOracle Z (D.oracle t x) (state t x))

def after (t : ℕ) (x : X) := bitOracle Z (D.oracle t x) (D.state t x)

def accept (T : ℕ) (x : X) := prob (D.test x) (D.state T x)

/-- The cost of changing free gates is evaluated on the actual trajectory
of the first endpoint, using both gates on that same vector. -/
def motion (t : ℕ) (x y : X) :=
  ‖D.layer t x (D.after t x) - D.layer t y (D.after t x)‖

@[simp] lemma unit_state (t : ℕ) (x : X) : ‖D.state t x‖ = 1 := by
  induction t with
  | zero => exact D.unit _
  | succ t h => rw [state,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,h]

@[simp] lemma unit_after (t : ℕ) (x : X) : ‖D.after t x‖ = 1 := by
  rw [after,LinearIsometryEquiv.norm_map,unit_state]

private lemma deviation (v w u : QuerySpace A Z)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) :
    ‖v - u‖ ^ 2 ≤ ‖w - u‖ ^ 2 + 2 * ‖v - w‖ := by
  have hi := (Complex.re_le_norm (inner ℂ (w-v) u)).trans
    (norm_inner_le_norm (𝕜:=ℂ) (w-v) u)
  rw [inner_sub_left,Complex.sub_re,norm_sub_rev w v,hu,mul_one] at hi
  rw [norm_sub_sq (𝕜:=ℂ) v,norm_sub_sq (𝕜:=ℂ) w,hv,hw,hu]
  change 1 ^ 2 - 2 * (inner ℂ v u).re + 1 ^ 2 ≤
    1 ^ 2 - 2 * (inner ℂ w u).re + 1 ^ 2 + 2 * ‖v - w‖
  linarith only [hi]

/-- Local squared-distance progress. The two terms in the parentheses
measure mass on the addresses where the two oracle strings differ. -/
lemma progress (t : ℕ) (x y : X) :
    ‖D.state (t+1) x - D.state (t+1) y‖ ^ 2 ≤ ‖D.state t x - D.state t y‖ ^ 2 +
      2 * (‖differenceProjection Z (D.oracle t x) (D.oracle t y) (D.state t x)‖ ^ 2 +
        ‖differenceProjection Z (D.oracle t y) (D.oracle t x) (D.state t y)‖ ^ 2) +
      2 * D.motion t x y := by
  have h := deviation (D.layer t x (D.after t x)) (D.layer t y (D.after t x))
    (D.layer t y (D.after t y)) (by simp) (by simp) (by simp)
  rw [← map_sub,LinearIsometryEquiv.norm_map] at h
  exact h.trans (add_le_add_left (oracle_step _ _ _ _) _)

end Process

end QGCT.Quantum.SatNeighbor
