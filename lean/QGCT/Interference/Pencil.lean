module

public import QGCT.Interference.Rotation

/-!
# Polynomial continuation from a positive walk to a fixed physical phase
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Interference

open Matrix QGCT.Cycles.Switching
variable {α X : Type*} [Fintype X] [DecidableEq X] (S : Set α)

open Polynomial

variable (g : Stage α X)

def pencil : Matrix X X (Polynomial ℚ) :=
  .of fun y x => (if y=x then 1 else 0) + (Polynomial.X-1)*C (mean S g y x)

def warm := (1 : Matrix X X ℚ) + mean S g

theorem warm_nonneg (y x : X) : 0 ≤ warm S g y x := by
  rw [warm,Matrix.add_apply,Matrix.one_apply]
  exact add_nonneg (by split <;> norm_num) (nonneg S g _ _)

theorem warm_pos (y x : X) (h : g.tag S x = g.tag S y) : 0 < warm S g y x := by
  rw [warm,Matrix.add_apply,Matrix.one_apply]
  exact add_pos_of_nonneg_of_pos (by split <;> norm_num) ((linked S g _ _).mpr h)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem specialize (z : R) (B : Stage α X → Matrix X X R)
    (hb : ∀ g : Stage α X, ∀ y x, aeval z (pencil S g y x) = B g y x)
    (D : Network α X) (t s : X) :
    aeval z (transport (pencil S) D t s) = transport B D t s := by
  induction D generalizing t s with
  | nil => simp [Matrix.one_apply]
  | cons g D ih =>
    rw [transport_cons,transport_cons,Matrix.mul_apply,Matrix.mul_apply,map_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [map_mul,ih,hb]

theorem at_two (D : Network α X) (t s : X) :
    aeval (2:ℚ) (transport (pencil S) D t s) = transport (warm S) D t s := by
  apply specialize
  intro g i j
  by_cases hi : i=j <;> norm_num [pencil,warm,hi]

theorem at_turn (D : Network α X) (t s : X) :
    aeval turn (transport (pencil S) D t s) = transport (rotate S) D t s := by
  apply specialize
  intro g i j
  simp [pencil,rotate,projection,Matrix.one_apply]
end QGCT.Interference
