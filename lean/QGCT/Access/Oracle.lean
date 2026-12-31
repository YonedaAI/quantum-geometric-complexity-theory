module

public import QGCT.Quantum.QueryBits
public import QGCT.Transfer.Phase
public import QGCT.Transfer.Prices

/-!
# One verifier with a free decision wire and exponential oracle cost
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

/-- The instance consists of a selector bit followed by the candidate itself. -/
def graph (x : BitString (m+1)) (w : BitString m) : Bool :=
  x 0 && marked (fun i => x i.succ) w

def flag (x : BitString (m+1)) : Bool :=
  decide (0 < Phase.born (graph x))

theorem graph_at (b : Bool) (z : BitString m) :
    graph (Fin.cons b z) = if b then marked z else fun _ => false := by
  funext w
  cases b <;> simp [graph]

theorem answer (x : BitString (m+1)) : graph x (fun i => x i.succ) = x 0 := by
  simp [graph, marked]

theorem born (x : BitString (m+1)) :
    Phase.born (graph x) = if x 0 then (1:ℝ) / 2^m else 0 := by
  rw [Phase.born_eq, Phase.count]
  by_cases h : x 0 = true
  · have he : graph x = marked (fun i => x i.succ) := by funext w; simp [graph,h]
    rw [he, accepting_marked]
    simp [h, BitString]
  · have he : graph x = fun _ => false := by funext w; simp [graph,h]
    rw [he]
    simp [h, accepting]

theorem flag_eq (x : BitString (m+1)) : flag x = x 0 := by
  unfold flag
  rw [born]
  cases x 0 <;> simp

theorem free (p : Price (m+1)) : p.value {flag (m := m)} = 0 := by
  have hs : {flag (m := m)} ⊆ inputs (m+1) :=
    Set.singleton_subset_iff.mpr ⟨0, funext fun x => (flag_eq x).symm⟩
  apply Nat.eq_zero_of_le_zero
  exact (p.mono hs).trans p.free.le

theorem direct (m : ℕ) : complexity interpretation (single (flag (m := m))) = 0 := by
  rw [← optimalPrice_singleton]
  exact free _

/-- The effect reports rejection. Only the oracle depends on the instance. -/
theorem hidden (v : QuerySpace (BitString m) Z) (hv : ‖v‖ = 1)
    (U : ℕ → QuerySpace (BitString m) Z ≃ₗᵢ[ℂ] QuerySpace (BitString m) Z)
    (T : ℕ) (A : Module.End ℂ (QuerySpace (BitString m) Z)) (hA : IsEffect A)
    (h : ∀ x : BitString (m+1),
      let p := prob A (queryRun v U (bitOracle Z (graph x)) T)
      if flag x then p ≤ 1/3 else 2/3 ≤ p) :
    2 ^ m ≤ 36 * T ^ 2 := by
  apply bitstring_query_lower_bound m v hv U T A hA
  · simpa [flag_eq, graph_at] using h (Fin.cons false (fun _ => false))
  · intro i
    simpa [flag_eq, graph_at] using h (Fin.cons true i)
end QGCT.Access
