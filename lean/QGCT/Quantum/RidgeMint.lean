module

public import QGCT.Quantum.RidgeEdits

/-!
# Four savings per assigned label from a pair and a marker
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {p : Wire n C.size} {b : Bool}
    {Y H : Finset (Fin C.size)} {T : Finset (Fin n)} {U V : Finset (Fin C.size)} {β : Fin n}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Pent.Comparator

open Quad.Comparator (coreSet Door)

variable (a : Comparator D k P X Y T b U V F β g h q u)

include a

lemma mint (hh : D.heavy k ⊆ Y) (hp : H ⊆ D.paid (8*P) Y T b)
    (hm : coreSet D T V {g,h} q ⊆ H) (h₁ : u ∉ H) (h₂ : v ∉ H)
    (hc : H.card + ({u,v} : Finset _).card = 4*T.card)
    (hr : D.Pair u b (.gate h) p)
    (he : u = v ∨ D.Promise (8*P) T (fun _ => b) b p v) :
    ∃ G, D.Dispatch k (8*P) T {β} H {u,v} (fun _ => b) G (fun _ => u) (fun _ => v) ∧
      Disjoint X (T ∪ {β}) ∧ Disjoint Y (insert u H) := by
  have hf : ({g,h} : Finset _) ⊆ H := fun _ h => hm (mem_insert_of_mem
    (mem_union_left _ (mem_union_right _ h)))
  exact a.relay_pair.mint hh hp (hf (by simp)) (hf (by simp)) h₁ h₂
    hc hr he

end Pent.Comparator

end QGCT.Quantum.Residual.Frame
