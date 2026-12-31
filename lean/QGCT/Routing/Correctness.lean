module

public import QGCT.Routing.Cost
public import QGCT.Alignment.Costs

/-!
# Local verifier calls characterize equality with a decision slice
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Routing

open Cslib QGCT.Cycles QGCT.Cycles.Switching
variable {I X J : Type*} {n : ℕ}

open Cslib.Complexity
variable {W : Type*}

/-- In the none branch a positive output must exhibit an accepting witness.
In the some branch every accepting witness forces the positive output. -/
def inspect (x : Bool) (V : W → Bool) (y : Option W) (w : W) : Bool :=
  match y with
  | none => !x || V w
  | some z => x || !V z

theorem sound [Nonempty W] (x : Bool) (V : W → Bool) :
    (∀ y, ∃ w, inspect x V y w = true) ↔ (x = true ↔ ∃ w, V w = true) := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simpa [inspect] using h none
    · rintro ⟨w,hw⟩
      obtain ⟨_,hh⟩ := h (some w)
      simpa [inspect,hw] using hh
  · intro h y
    cases y with
    | none =>
      cases x with
      | true => simpa [inspect] using h.mp rfl
      | false => exact ⟨Classical.arbitrary W,rfl⟩
    | some z =>
      refine ⟨z,?_⟩
      rcases Bool.eq_false_or_eq_true (V z) with hz|hz
      · simp [inspect,h.mpr ⟨z,hz⟩]
      simp [inspect,hz]

variable (D : Description)

abbrev Example (m : ℕ) := BitString m × Option (BitString (D.length.eval m))

def exampleAt (m : ℕ) : Fin (Fintype.card (Example D m)) ≃ Example D m :=
  (Fintype.equivFin _).symm

variable {m : ℕ} (f : I → BooleanFunction m)

def checks : Checks I (Fintype.card (Example D m)) (BitString (D.length.eval m)) :=
  fun i j w =>
    let t := exampleAt D m j
    inspect (f i t.1) (Alignment.sliceTest D t.1) t.2 w

theorem correct (i : I) :
    (∀ j, ∃ w, checks D f i j w = true) ↔ f i = D.language.slice m := by
  constructor
  · intro h
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [Alignment.slice_iff, ← sound]
    intro y
    obtain ⟨j,hj⟩ := (exampleAt D m).surjective (x,y)
    simpa [checks,hj] using h j
  · intro h j
    let t := exampleAt D m j
    change ∃ w, inspect (f i t.1) (Alignment.sliceTest D t.1) t.2 w = true
    rw [h]
    exact (sound _ _).mpr (Alignment.slice_iff D t.1) _
end QGCT.Routing
