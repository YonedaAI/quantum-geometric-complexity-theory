module

public import QGCT.Access.Oracle
public import QGCT.Quantum.HiddenBounds

/-!
# Optimal copy cost for the same free decision
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Access

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum

variable {m n : ℕ} {Z : Type*} [Fintype Z]

open Cslib.Quantum (POVM)
open Filter Topology

/-- A joint measurement gets k copies of the flagged state. Its outcome
true reports that the original verifier rejects every witness. -/
def fromCopies (m k : ℕ) : Prop :=
  ∃ M : POVM Bool (Fin k → BitString m × Bool), ∀ x : BitString (m+1),
    let p := M.prob (copies k (graph x)) true
    if flag x then p ≤ 1/3 else 1 - p ≤ 1/3

theorem copies_iff (m k : ℕ) : fromCopies m k ↔ detectsHidden (BitString m) k := by
  constructor
  · rintro ⟨M,h⟩
    refine ⟨M,?_,fun z => ?_⟩
    · simpa [flag_eq, graph_at] using h (Fin.cons false (fun _ => false))
    · simpa [flag_eq, graph_at] using h (Fin.cons true z)
  · rintro ⟨M,h₀,h₁⟩
    refine ⟨M,fun x => ?_⟩
    have hx : x = Fin.cons (x 0) (fun i => x i.succ) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [hx]
    cases h : x 0
    · simpa [flag_eq, graph_at] using h₀
    · simpa [flag_eq, graph_at] using h₁ (fun i => x i.succ)

/-- A fixed circuit price is zero on every slice while even collective
observations of many copies have an exponential threshold. -/
theorem separation :
    (∀ m, complexity interpretation (single (flag (m := m))) = 0) ∧
    ∃ c : ℕ → ℕ, (∀ m, IsLeast {k | fromCopies m k} (c m)) ∧
      Tendsto (fun m => (c m : ℝ) / 2^m) atTop (𝓝 (Real.log 2 / 2)) := by
  refine ⟨direct,fun m => minimumHiddenCopies (BitString m),fun m => ?_,
    bitstring_minimumHiddenCopies_limit⟩
  exact ⟨(copies_iff _ _).mpr minimumHiddenCopies_spec,
    fun k hk => minimumHiddenCopies_le ((copies_iff _ _).mp hk)⟩
end QGCT.Access
