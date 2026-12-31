module

public import QGCT.Quantum.EchoTradeoff

/-!
# Translation-invariant equality classes of Boolean signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical

def shift (x y : I → Bool) : I → Bool := fun i => x i ^^ y i

lemma shift_comm (x y : I → Bool) : shift x y = shift y x := by
  funext i
  exact Bool.xor_comm _ _

@[simp] lemma cancel (x y : I → Bool) : shift x (shift x y) = y := by
  funext i
  simp [shift]

@[simp] lemma cancel' (x y : I → Bool) : shift (shift x y) y = x := by
  funext i
  simp [shift]

def Constant (P : (I → Bool) → Bool) := ∀ x y, P x = P y

/-- A fixed unary transformation, including a copy or a complement. -/
def Unary (P Q : (I → Bool) → Bool) := ∀ x y, P x = P y → Q x = Q y

/-- Over the Boolean cube, translation invariance of the equality relation
is an equivalent formulation of being affine over the two-element field. -/
def Affine (P : (I → Bool) → Bool) := ∀ x y z, P x = P y → P (shift x z) = P (shift y z)

lemma Unary.refl (P : (I → Bool) → Bool) : Unary P P := fun _ _ h => h

lemma Constant.after (h : Constant Q) (P : (I → Bool) → Bool) : Unary P Q := fun _ _ _ => h _ _

lemma Unary.trans (h : Unary P Q) (g : Unary Q R) : Unary P R :=
  fun x y e => g x y (h x y e)

lemma Unary.converse (h : Unary P Q) (hn : ¬Constant Q) : Unary Q P := by
  intro x y e
  by_contra ne
  have he (z : I → Bool) : Q z = Q x := by
    rcases show P z = P x ∨ P z = P y from by
      cases hx : P x <;> cases hy : P y <;> cases hz : P z <;> simp_all with h'|h'
    · exact h _ _ h'
    exact (h _ _ h').trans e.symm
  exact hn fun a b => (he a).trans (he b).symm

lemma Constant.affine (h : Constant P) : Affine P := fun _ _ _ _ => h _ _

lemma Unary.affine (h : Unary P Q) (hp : Affine P) : Affine Q := by
  by_cases hq : Constant Q
  · exact hq.affine
  exact fun x y z e => h _ _ (hp _ _ z (h.converse hq _ _ e))

lemma Affine.equiv (h : Affine P) (x y z : I → Bool) :
    P (shift x z) = P (shift y z) ↔ P x = P y :=
  ⟨fun e => by simpa only [cancel'] using h _ _ z e,h x y z⟩

lemma Affine.toggle (h : Affine P) (i : I) (he : P (Echo.flip x i) ≠ P x) (y) :
    P (Echo.flip y i) ≠ P y := by
  have h' : shift (Echo.flip x i) (shift x y) = Echo.flip y i := by
    funext j
    by_cases he : j = i
    · subst j
      simp [shift]
    simp [shift,flip_other _ he]
  simpa only [h',cancel] using mt (h.equiv (Echo.flip x i) x (shift x y)).mp he

end QGCT.Quantum.Nonlinear
