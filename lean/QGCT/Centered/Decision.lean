module

public import QGCT.Centered.Probe

/-!
# A one-unit test at polynomial bit width characterizes the nonuniform goal
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

def probeWidth (m r : ℕ) := Catalog.bits m r + 1

theorem polynomial_width {r : ℕ → ℕ} (h : PolynomiallyBounded r) :
    PolynomiallyBounded (fun n => probeWidth n (r n)) := by
  have hp : PolynomiallyBounded (fun n => r n * (3 + 2 * (n + r n)) + 1) := by fun_prop
  exact hp.mono_of_le fun n => Nat.add_le_add_right (Catalog.bits_poly n (r n)) 1

def Outruns (L : Language Bool) := ∀ k t : ℕ, ∃ n ≥ t,
  probe (n^k) {L.slice n} = floorRank n (n^k) + 1

theorem outruns_iff (L : Language Bool) :
    Outruns L ↔ ¬ PolynomiallyBounded (excess L) := by
  unfold Outruns PolynomiallyBounded
  simp only [probe_singleton,Filter.EventuallyLE,Filter.eventually_atTop, excess_eq]
  push Not
  rfl

def ProbeGap (q : ℕ) := ∃ d : Description, Outruns (Pairing.detected q d)

theorem probe_transfer (q : ℕ) (hq : q ≠ 0) :
    YonedaAI.StrongerGoal ↔ ProbeGap q := by
  rw [explicit_transfer q hq, ProbeGap, ExplicitGap]
  exact exists_congr fun _ => (outruns_iff _).symm

theorem probe_sufficient {q : ℕ} (hq : q ≠ 0) (h : ProbeGap q) :
    YonedaAI.UniformGoal :=
  YonedaAI.sufficient (YonedaAI.nonuniform_contract.mp ((probe_transfer q hq).mpr h))
end QGCT.Centered
