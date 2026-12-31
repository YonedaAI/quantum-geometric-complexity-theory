module

public import QGCT.Quantum.UniversalCrossing

/-!
# The universal crossing condition can be supplied without changing any output
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Universal

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {n m k l d s : ℕ}
    {p : Program signature n k} {q : Program signature n l}
    {r : Program signature n m}
    {X Y Z : Type}

open QGCT.Quantum.Echo

variable {C : Circuit signature n 1} {x y : BitString n}
    {A : Finset (Site C)} {a b : Site C}

def Equivalent (C D : Circuit signature n 1) :=
  ∀ x, D.program.trace interpretation x (D.outputs 0) =
    C.program.trace interpretation x (C.outputs 0)

lemma Equivalent.trans {D E : Circuit signature n 1}
    (h : Equivalent C D) (e : Equivalent D E) : Equivalent C E :=
  fun x => (e x).trans (h x)

lemma Equivalent.computes {D : Circuit signature n 1} {f : BooleanFunction n}
    (h : Equivalent C D) (hc : C.Computes interpretation (single f)) :
    D.Computes interpretation (single f) := by
  intro x
  funext j
  rw [Subsingleton.elim j 0]
  exact (h x).trans (congrFun (hc x) 0)

/-- The output can remain the original wire. All added observations are
actual traces, obtained through ordinary fan-in-two gates. -/
theorem preserve [NeZero n] (C : Circuit signature n 1) :
    ∃ D : Circuit signature n 1, Extends C.program D.program ∧ D.size ≤ C.size+rate*n ∧
      Equivalent C D ∧ Overlap D.program ∧ UniversalCrossing D := by
  obtain ⟨l,q,e,hl,hq⟩ := extension C.program
  obtain ⟨w,hw⟩ := e.keep
    (show Available C.program (fun x => C.program.trace interpretation x (C.outputs 0)) from
      ⟨_,fun _ => rfl⟩)
  exact ⟨⟨q,fun _ => w⟩,e,hl,hw,hq,hq.crossing⟩


end QGCT.Quantum.Universal
