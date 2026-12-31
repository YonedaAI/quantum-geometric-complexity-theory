module

public import QGCT.Quantum.RidgeTrace

/-!
# Replacing an exposed pair by a constant and a positive copy
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)}
    {T : Finset (Fin n)} {U V : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma relay_pair : D.RelayPair k P X Y T b β g h u := by
  obtain ⟨v,hv,hs⟩ := a.other_color
  exact ⟨a.grade,a.targets,⟨le_trans (by decide) a.label_min,a.label_cap⟩,a.hβ,a.readers,a.clean_label,a.forced,
    ⟨_,hs,a.assigned _ hv⟩,a.after⟩

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
