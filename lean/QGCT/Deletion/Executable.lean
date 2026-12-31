module

public import QGCT.Deletion.Position

/-!
# A verified three-answer test independent of SAT labels
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

/-- The input is a triple of words and the reported answers in the same order.
Only the syntax of the decoded formulas and unit-clause consistency are needed. -/
def conflict (x y z : Word) (a b c : Bool) : Bool :=
  (decide (y = x ∧ z = x) && thin x && decide (¬(a = true ↔ leaf x = true))) ||
  (splits x y z && decide (¬(a = true ↔ b = true ∨ c = true)))

theorem conflict_iff (f : Word → Bool) (x y z : Word) :
    conflict x y z (f x) (f y) (f z) = true ↔ Fails {w | f w = true} x y z := by
  simp only [conflict,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    thin_iff,splits_iff,Fails,Set.mem_ofPred,and_assoc]

theorem refutes {x y z : Word} {a b c : Bool} (h : conflict x y z a b c = true)
    {F : Set Word} (hx : x ∈ F ↔ a = true) (hy : y ∈ F ↔ b = true)
    (hz : z ∈ F ↔ c = true) :
    ¬ Right F x ∨ ¬ Right F y ∨ ¬ Right F z := by
  have hh : Fails F x y z := by
    simpa only [conflict,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      thin_iff,splits_iff,Fails,hx,hy,hz,and_assoc] using h
  by_contra! hr
  exact detects.mp ((hh.congr hr.1 hr.2.1 hr.2.2).detect) (correct x)

open Uniform.Search Cslib.Complexity.UniformDiagonalization

theorem executable :
    YonedaAI.UniformGoal ↔ ∀ i : ℕ, ∃ x y z,
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  rw [per_index]
  exact forall_congr' fun i => exists_congr fun x => detected.trans
    (exists_congr fun y => exists_congr fun z => (conflict_iff (fun w => pIndexed (i,w)) x y z).symm)

theorem first_conflicts (i : ℕ) (hi : i+1 < 2^161) :
    ∃ x y z : Word, x.length ≤ 4 ∧ y.length ≤ 4 ∧ z.length ≤ 4 ∧
      conflict x y z (pIndexed (i,x)) (pIndexed (i,y)) (pIndexed (i,z)) = true := by
  obtain ⟨x,hx,h⟩ := finite_hit i hi
  obtain ⟨y,z,hf⟩ := detected.mp h
  exact ⟨x,y,z,hx,hf.lengths.1.trans hx,hf.lengths.2.trans hx,
    (conflict_iff (fun w => pIndexed (i,w)) x y z).mpr hf⟩
end QGCT.Deletion
