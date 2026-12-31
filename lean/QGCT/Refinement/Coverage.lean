module

public import QGCT.Refinement.Signals

/-!
# Counting tuple mismatches as a coverage valuation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Refinement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Transport QGCT.Coverage
variable {m n j : ℕ} (e : Fin j ≃ BooleanFunction m)
  (L R : BooleanFunction m → BooleanFunction n)

def mass (X : Type*) : Weights X := ⟨fun _ => 1, fun _ => zero_le_one⟩

theorem coverage_edits (T : Type*) [Fintype T] [DecidableEq T] (S : Pool m) :
    value (mass (T → BitString n)) (tests L R) S =
      (edits T (tags e L S) (tags e R S) : ℝ) := by
  have he : (univ.filter (fun x : T → BitString n => ¬ S ⊆ tests L R x)) =
      (loops (liftLabels T (tags e L S)) (liftLabels T (tags e R S)))ᶜ := by
    ext x
    simp only [mem_filter, mem_univ, true_and,mem_compl,in_loops,tests_iff]
  unfold value Weights.total
  have hv : ∀ x : T → BitString n, QGCT.Coverage.ind (¬ S ⊆ tests L R x) =
      if ¬ S ⊆ tests L R x then (1:ℝ) else 0 := by
    intro x
    by_cases hs : S ⊆ tests L R x <;> simp [hs, QGCT.Coverage.ind]
  simp only [mass,one_mul,hv,Finset.sum_boole,he,edits]

theorem edits_ceiling (T : Type*) [Fintype T] [DecidableEq T] (c : ℝ) (hc : 0 ≤ c)
    (hfree : edits T (tags e L (inputs m)) (tags e R (inputs m)) = 0)
    (hstep : ∀ (o : Circuits.Boolean.Op)
      (v : Fin (Circuits.Boolean.signature.Arity o) → BooleanFunction m),
      (edits T (tags e L (insert (applyGate o v) (Set.range v)))
        (tags e R (insert (applyGate o v) (Set.range v))) : ℝ) ≤
      (edits T (tags e L (Set.range v)) (tags e R (Set.range v)) : ℝ) + c)
    (f : BooleanFunction m) :
    (edits T (tags e L {f}) (tags e R {f}) : ℝ) ≤ (40 + 2816*m)*c := by
  rw [← coverage_edits]
  apply ceiling_of_step _ _ hc
  · rw [coverage_edits e,hfree,Nat.cast_zero]
  · intro o v
    rw [coverage_edits e,coverage_edits e]
    exact hstep o v
end QGCT.Refinement
