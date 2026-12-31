module

public import QGCT.Quantum.NonlinearWeight

/-!
# Each nonconstant affine output attaches to a parent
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

def trace (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) (x : J → Bool) :=
  T.wires C x w

def Parent (C : Circuit signature n 1) (u w : Wire n C.size) :=
  ∃ g : Fin C.size, w = .gate g ∧ ∃ a, (C.program.lines g).wires a = u

lemma Parent.rank (h : Parent C u w) : u.rank < w.rank := by
  obtain ⟨g,rfl,a,rfl⟩ := h
  exact C.program.rank_lt_of_lines_eq g rfl a

def Attaches (T : Test f J) (C : Circuit signature n 1) (w : Wire n C.size) :=
  ∃ u, Parent C u w ∧ Tied (trace T C u) (trace T C w)

private lemma line (L : Line signature n C.size) (F : Wire n C.size → (J → Bool) → Bool)
    (P : (J → Bool) → Bool)
    (he : ∀ x, P x = interpretation L.op (fun a => F (L.wires a) x))
    (ha : Affine P) (hc : ¬Constant P) : ∃ a, Tied (F (L.wires a)) P := by
  rcases L with ⟨p,t⟩
  change Op at p
  cases p with
  | const b => exact False.elim (hc (fun x y => (he x).trans (he y).symm))
  | not =>
    refine ⟨0,.inl ?_⟩
    intro x y h
    exact (he x).trans ((congrArg Bool.not h).trans (he y).symm)
  | and =>
    change ∀ x, P x = (F (t 0) x && F (t 1) x) at he
    have h (x) : P x = false ↔ F (t 0) x = false ∨ F (t 1) x = false := by
      rw [he]
      cases F (t 0) x <;> cases F (t 1) x <;> decide
    rcases ha.tied_of_cover false h with h | h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩
  | or =>
    change ∀ x, P x = (F (t 0) x || F (t 1) x) at he
    have h (x) : P x = true ↔ F (t 0) x = true ∨ F (t 1) x = true := by
      rw [he]
      cases F (t 0) x <;> cases F (t 1) x <;> decide
    rcases ha.tied_of_cover true h with h | h
    · exact ⟨0,h⟩
    exact ⟨1,h⟩

lemma attach_affine (ha : Affine (T.signal C g)) (hc : ¬Constant (T.signal C g)) :
    Attaches T C (.gate g) := by
  obtain ⟨a,h⟩ := line (C:=C) (C.program.lines g) (trace T C) (T.signal C g)
    (fun x => C.program.trace_gate _ (T.row x) g) ha hc
  exact ⟨_,⟨g,rfl,a,rfl⟩,h⟩


end QGCT.Quantum.Nonlinear
