module

public import QGCT.Access.Copies
public import QGCT.BooleanSemantics.MaskedFunctions

/-!
# The exact circuit cost of aligning two oracle experiments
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

open BooleanSemantics

/-- A shear of the public instance labels. The inverse is the same shear. -/
def shear (f : BooleanFunction m) (x : BitString (m+1)) : BitString (m+1) :=
  Fin.cons (balancedLift f x) (Fin.tail x)

theorem twice (f : BooleanFunction m) : Function.Involutive (shear f) := by
  intro x
  funext i
  cases i using Fin.cases with
  | zero => simp [shear,balancedLift]
  | succ i => simp [shear, Fin.tail_def]

def perm (f : BooleanFunction m) : Equiv.Perm (BitString (m+1)) :=
  ⟨shear f, shear f, twice f, twice f⟩

/-- The oracle table as a function of the public instance. -/
def experiment (f : BooleanFunction m) := graph ∘ (perm f)

theorem evaluate (f : BooleanFunction m) (x : BitString (m+1)) (w : BitString m) :
    experiment f x w = (balancedLift f x && decide (w = Fin.tail x)) := by
  change graph (shear f x) w = _
  apply Bool.eq_iff_iff.mpr
  simp [shear, graph, marked, Fin.tail_def]
  intro _
  exact decide_eq_true_iff.symm

theorem outcome (f : BooleanFunction m) (x : BitString (m+1)) :
    decide (0 < Phase.born (experiment f x)) = balancedLift f x := by
  change flag (shear f x) = _
  rw [flag_eq]
  simp [shear]

/-- Even statistics depending on the entire table have exactly the same
law under a uniform instance, by a bijection independent of the statistic. -/
theorem same_law {R : Type*} [AddCommMonoid R] (f : BooleanFunction m)
    (F : (BitString m → Bool) → R) :
    ∑ x, F (experiment f x) = ∑ x, F (graph x) :=
  Equiv.sum_comp (perm f) (fun x => F (graph x))

theorem first (h : BitString (m+1) → BitString (m+1)) :
    complexity interpretation (single fun x => h x 0) ≤ complexity interpretation h := by
  let select : Fin 1 → Fin (m+1) := fun _ => 0
  have he := complexity_comp_le (I := interpretation) h (fun x => x ∘ select)
  simp only [complexity_wiring, Nat.add_zero] at he
  exact he

theorem lower (f : BooleanFunction m) (h : BitString (m+1) → BitString (m+1))
    (hh : ∀ x, decide (0 < Phase.born (experiment f x)) = flag (h x)) :
    complexity interpretation (single (balancedLift f)) ≤ complexity interpretation h := by
  have eq : balancedLift f = fun x => h x 0 := by
    funext x
    rw [← outcome, hh, flag_eq]
  rw [eq]
  exact first h

theorem upper (f : BooleanFunction m) :
    complexity interpretation (shear f) ≤ complexity interpretation (single (balancedLift f)) := by
  obtain ⟨c,hc,he⟩ := exists_computes_size_eq_complexity
    (I := interpretation) (f := single (balancedLift f))
  let d : Circuit signature (m+1) (m+1) :=
    ⟨c.program, Fin.cons (c.outputs 0) (fun i : Fin m => .input i.succ)⟩
  have hd : d.Computes interpretation (shear f) := by
    intro x
    funext i
    cases i using Fin.cases with
    | zero =>
      change c.eval interpretation x 0 = shear f x 0
      simp only [shear, Fin.cons_zero]
      simpa [single] using congrFun (hc x) 0
    | succ i =>
      change c.program.wireFunction interpretation (d.outputs i.succ) x = _
      simp [d,shear,Program.wireFunction,Fin.tail_def]
  exact (complexity_le_of_computes d hd).trans he.le

/-- Even a noninjective recoding required only to preserve the decision
has to pay at least the cost of this table-preserving involution. -/
theorem optimal (f : BooleanFunction m) :
    IsLeast {c | ∃ h : BitString (m+1) → BitString (m+1),
      (∀ x, decide (0 < Phase.born (experiment f x)) = flag (h x)) ∧
      complexity interpretation h = c}
      (complexity interpretation (single (balancedLift f))) := by
  constructor
  · exact ⟨shear f, fun _ => rfl, le_antisymm (upper f) (lower f _ (fun _ => rfl))⟩
  · rintro _ ⟨h,hh,rfl⟩
    exact lower f h hh
end QGCT.Access
