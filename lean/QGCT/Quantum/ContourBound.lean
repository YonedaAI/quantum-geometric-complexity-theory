module

public import QGCT.Quantum.ContourTally

/-!
# A size-uniform loss of common predecessors
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

/-- At least (4t+4)/13 of the t leaf labels lack an exterior common
predecessor. The only size dependence is the linear footprint budget. -/
theorem exterior_bound (h : D.NoTrial k K e X Y) (hb : D.Bound K)
    (he : 11*T.card ≤ e) :
    13*(D.exteriorPairs k X Y T V).card + 4 ≤ 9*T.card := by
  have hf := a.boundary h hb (by omega)
  rcases eq_empty_or_nonempty (D.exteriorPairs k X Y T V) with hn|hn
  · rw [hn,card_empty]
    have := a.total
    have := a.width
    omega
  obtain ⟨r⟩ := a.index
  have h₁ := a.tally r h hb rfl hn rfl (by omega)
  have h₂ : ((r.later F).image r.tag).card ≤ F.card :=
    card_image_le.trans (card_le_card (filter_subset _ _))
  omega

theorem weighted_bound (h : D.NoTrial k K e X Y) (hb : D.Bound K)
    (he : 11*T.card ≤ e) :
    13*(D.incoming k X Y U).card + 4 ≤
      9*U.card + 13*(D.outgoing k X Y V).card := by
  have := a.exterior_bound h hb he
  have := a.count
  have := a.total
  omega

end FullBasin

end QGCT.Quantum.Residual.Frame
