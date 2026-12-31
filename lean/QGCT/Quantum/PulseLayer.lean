module

public import QGCT.Quantum.PulseReach

/-!
# Equal shell values confine every change to a short directed cone
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n r s t h : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g : Fin C.size} {w : Wire n C.size} {x y : BitString n}
    {A B : Finset (Fin n)}

open scoped Classical

abbrev read (C : Circuit signature n 1) (x : BitString n) := C.program.trace interpretation x

def layer (C : Circuit signature n 1) (A : Finset (Fin n)) (t : ℕ) :=
  univ.filter fun g : Fin C.size =>
    Near C A (t+1) (.gate g) ∧ ¬ Near C A t (.gate g)

lemma layer_iff : g ∈ layer C A t ↔
    Near C A (t+1) (.gate g) ∧ ¬ Near C A t (.gate g) := by simp [layer]

lemma disjoint_layers (C : Circuit signature n 1) (A : Finset (Fin n)) (h : s ≠ t) :
    Disjoint (layer C A s) (layer C A t) := by
  apply disjoint_left.mpr
  intro g hs ht
  obtain ⟨hs,hs'⟩ := layer_iff.mp hs
  obtain ⟨ht,ht'⟩ := layer_iff.mp ht
  rcases h.lt_or_gt with h|h
  · exact ht' (hs.mono h)
  exact hs' (ht.mono h)

lemma from_operand (h : read C x (.gate g) ≠ read C y (.gate g)) :
    ∃ j, read C x ((C.program.lines g).wires j) ≠ read C y ((C.program.lines g).wires j) := by
  by_contra! he
  apply h
  change C.program.eval interpretation x g = C.program.eval interpretation y g
  rw [← C.program.lines_eval,← C.program.lines_eval]
  unfold Line.eval
  congr 1
  exact funext he

theorem confined (hx : ∀ i, x i ≠ y i → i ∈ A)
    (he : ∀ g ∈ layer C A t, read C x (.gate g) = read C y (.gate g))
    (w : Wire n C.size) (hw : read C x w ≠ read C y w) : Near C A t w := by
  induction w using WellFounded.induction (measure Wire.rank).wf with
  | h w ih =>
    cases w with
    | input i => exact near_input.mpr (hx i hw)
    | gate g =>
      obtain ⟨j,hj⟩ := from_operand hw
      have h₁ := ih _ (C.program.rank_lt_of_lines_eq g rfl j) hj
      exact by_contra fun h => hw (he g (layer_iff.mpr ⟨h₁.step,h⟩))

def Separate (C : Circuit signature n 1) (A B : Finset (Fin n)) (r : ℕ) :=
  ∀ g : Fin C.size, Near C A r (.gate g) → ¬Near C B r (.gate g)

lemma near_union : Near C (A ∪ B) t w ↔ Near C A t w ∨ Near C B t w := by
  simp [Near,or_and_right,exists_or]

end QGCT.Quantum.Pulse
