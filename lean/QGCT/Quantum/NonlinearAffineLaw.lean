module

public import QGCT.Quantum.NonlinearTradeoff

/-!
# Affine signal identities on the selector cube
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

def origin (I : Type) := fun _ : I => false

@[simp] lemma shift_zero (x : I → Bool) : shift (origin I) x = x := by
  funext i
  simp [shift,origin]

@[simp] lemma zero_shift (x : I → Bool) : shift x (origin I) = x := by
  rw [shift_comm,shift_zero]

private lemma xor_equal (a b c d : Bool) :
    (a = b ↔ c = d) ↔ (a ^^ b) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma Affine.difference (h : Affine P) (x y z) :
    (P (shift x z) ^^ P (shift y z)) = (P x ^^ P y) :=
  (xor_equal _ _ _ _).mp (h.equiv x y z)

lemma affine_iff : Affine P ↔
    ∀ x y, (P (shift x y) ^^ P y) = (P x ^^ P (origin I)) := by
  constructor
  · intro h x y
    simpa only [shift_zero] using h.difference x (origin I) y
  intro h x y z e
  have he : (P (shift x z) ^^ P z) = (P (shift y z) ^^ P z) := by rw [h,h,e]
  exact Bool.xor_left_inj.mp he

lemma Affine.translates (h : Affine P) (x y z) :
    P (shift z (shift x y)) = P z ↔ P x = P y := by
  rw [shift_comm]
  have e := h.equiv (shift x y) (origin I) z
  rw [shift_zero] at e
  have e' := h.equiv x y y
  have hz : shift y y = origin I := by funext i; simp [shift,origin]
  rw [hz] at e'
  exact e.trans e'


end QGCT.Quantum.Nonlinear
