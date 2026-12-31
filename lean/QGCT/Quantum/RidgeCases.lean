module

public import QGCT.Quantum.RidgeMaximal

/-!
# Only large boundaries with many returns remain
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {h : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)}
    {e : ℕ} {U V : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent

variable (a : D.Pent k P X Y T b U V F)

include a

/-- With a maximal dispatch every nonterminal uniform component
has distinct external labels. Five exits require at least four
returning labels, six exits require at least three. -/
theorem cases (he : D.ExcludesPent k P X Y)
    (hn : ¬ D.TerminalPair k X Y U V) :
    ¬ D.Repeated k X Y F ∧
    ((F.card = 5 ∧ 4 ≤ (F ∩ D.marks T).card ∧
        (Quad.extra D P Y T b V F).card ≤ (F ∩ D.marks T).card) ∨
      (F.card = 6 ∧ 3 ≤ (F ∩ D.marks T).card ∧
        (Quad.extra D P Y T b V F).card < (F ∩ D.marks T).card)) := by
  have hf : 3 ≤ F.card := by
    have := a.min
    exact le_of_not_gt fun e => hn (a.paired (by omega))
  have hp := he a hf
  refine ⟨hp,?_⟩
  have h₁ : (F ∩ D.marks T).card ≤ F.card := card_le_card inter_subset_left
  have h₂ : F.card ≤ 5 → 13 < 2*F.card+(F ∩ D.marks T).card :=
    fun h => lt_of_not_ge fun e => hp (a.collision h e)
  have := a.upper
  have := a.pressure
  have := a.capacity
  have := a.size
  omega

end Pent

end QGCT.Quantum.Residual.Frame
