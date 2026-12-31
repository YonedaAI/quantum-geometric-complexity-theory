module

public import QGCT.Quantum.NonlinearGate

/-!
# A forest rooted at the genuine nonlinear gate signals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo
open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


variable {T : Test f J} {u : Wire n C.size}

/-- A genuinely nonlinear gate has a nonaffine output and computes
neither a copy nor a negation of any single operand on the selector. -/
def Genuine (T : Test f J) (C : Circuit signature n 1) (g : Fin C.size) :=
  ¬Affine (T.signal C g) ∧
    ∀ u, Parent C u (.gate g) → ¬Unary (trace T C u) (T.signal C g)

lemma genuine_of_free (h : ¬Attaches T C (.gate g)) (hc : ¬Constant (T.signal C g)) :
    Genuine T C g :=
  ⟨fun a => h (attach_affine a hc),fun u hu e => h ⟨u,hu,.inl e⟩⟩

def root (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) : Wire n C.size :=
  if h : Attaches T C w then root T C h.choose else w
termination_by w.rank
decreasing_by exact h.choose_spec.1.rank

lemma root_step (h : Attaches T C w) : root T C w = root T C h.choose := by
  rw [root,dite_eq_left h]

lemma root_stop (h : ¬Attaches T C w) : root T C w = w := by
  rw [root,dite_eq_right h]

lemma root_free (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) :
    ¬Attaches T C (root T C w) := by
  by_cases h : Attaches T C w
  · rw [root_step h]
    exact root_free _ _ h.choose
  rwa [root_stop h]
termination_by w.rank
decreasing_by exact h.choose_spec.1.rank

@[simp] lemma root_fixed (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) :
    root T C (root T C w) = root T C w := root_stop (root_free _ _ _)

lemma root_tied (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) :
    Tied (trace T C (root T C w)) (trace T C w) := by
  by_cases h : Attaches T C w
  · rw [root_step h]
    exact (root_tied _ _ h.choose).trans h.choose_spec.2
  rw [root_stop h]
  exact Tied.refl _
termination_by w.rank
decreasing_by exact h.choose_spec.1.rank


end QGCT.Quantum.Nonlinear
