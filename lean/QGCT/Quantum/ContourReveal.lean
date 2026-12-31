module

public import QGCT.Quantum.ContourBoundary

/-!
# Exceptional exits must change on a projected cube
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical

namespace ControlledCut

variable (a : D.ControlledCut i U B H)

/-- If the output is a projection on every filling of the controlled
coordinates, then the exceptional exits cannot all be constant.
The condition concerns the actual pins, with no universal quantifier
over their other values. -/
theorem variation (hx : Fixed x D.z a.pins)
    (hp : ∀ y, Varies x y a.labels → π y ∧ sig C D.out y = y i) :
    ∃ y, Varies x y a.labels ∧ ∃ g ∈ H, sig C g y ≠ sig C g x := by
  by_contra! hn
  let E := D.restrictAt x H a.free
  let e := a.fence x
  have go (y) (hy : Varies y x (e.labels ∪ e.pins)) (hz : Fixed y D.z a.pins) :
      Varies x y a.labels := by
    intro j hj
    by_cases hr : j ∈ a.pins
    · exact (hx _ hr).trans (hz _ hr).symm
    exact (hy _ (notMem_union.mpr ⟨hj,fun h => hr (a.covered _ h)⟩)).symm
  let p : E.Prepared i U B :=
    ⟨e,x,fun y hy hz => ⟨(hp y (go y hy hz)).1,hn y (go y hy hz)⟩⟩
  obtain ⟨y,z,lo,hi,_,eq⟩ := p.collision x
  have hv (y) : Varies x (p.ready y) a.labels := by
    intro j hj
    by_cases h : j ∈ e.pins
    · exact (hx j (a.covered x h)).trans (p.fixed y _ h).symm
    exact (p.vary y _ (notMem_union.mpr ⟨hj,h⟩)).symm
  have hg (y) : p.gate E.out y = y i := by
    rw [p.live E.keep]
    exact (hp _ (hv y)).2.trans (p.value y (mem_insert_self _ _))
  have : p.reverse = !p.reverse :=
    ((hg y).trans lo).symm.trans ((eq _ a.output).trans ((hg z).trans hi))
  cases c : p.reverse <;> simp [c] at this

end ControlledCut

end QGCT.Quantum.Residual.Frame
