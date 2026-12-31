module

public import QGCT.Quantum.UniversalUse

/-!
# Every gate can be put on a path to the output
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

variable {F : X → Signal n} {G : Y → Signal n} {H : Z → Signal n}
    {a b : Signal n} {x y : BitString n}

open QGCT.Quantum.Parity

variable {w : Wire n k}

lemma Covered.next (h : Covered p w (s+1)) (hs : s < k) :
    Covered (attach p w ⟨s,hs⟩) (.gate (Fin.last (k+1))) s := by
  let j : Fin k := ⟨s,hs⟩
  let u := either w (.gate j)
  let v := both w.castSucc (.gate (Fin.last k))
  have hw : Used (p.gate u) w.castSucc := Used.last p u (0:Fin 2)
  have hj : Used (p.gate u) (Wire.gate j).castSucc := Used.last p u (1:Fin 2)
  intro g
  refine Fin.lastCases (fun _ => .inl rfl) (fun t => ?_) g
  refine Fin.lastCases (fun _ => .inr (Used.last (p.gate u) v (1:Fin 2))) (fun i hi => ?_) t
  change s ≤ i.val at hi
  apply Or.inr
  suffices e : Used (p.gate u) (Wire.gate i).castSucc from e.next v
  rcases hi.eq_or_lt with he|he
  · rw [show i = j from Fin.ext he.symm]
    exact hj
  rcases h _ he with e|e
  · rw [e]
    exact hw
  exact e.next u

lemma cover (p : Program signature n k) (w : Wire n k) (s : ℕ) (hs : s ≤ k) (h : Covered p w s) :
    ∃ l, ∃ q : Program signature n l, ∃ v : Wire n l,
      Extends p q ∧ l ≤ k+2*s ∧ Covered q v 0 ∧
        ∀ x, q.trace interpretation x v = p.trace interpretation x w := by
  induction s generalizing k with
  | zero => exact ⟨k,p,w,.refl,le_rfl,h,fun _ => rfl⟩
  | succ s ih =>
    obtain ⟨l,q,v,e,hl,hq,he⟩ := ih _ _ (by omega) (h.next hs)
    have ht : Extends p (attach p w ⟨s,hs⟩) := .step (.step .refl _) _
    exact ⟨l,q,v,ht.trans e,by omega,hq,fun x => (he x).trans (attach_eval _ _ _ _)⟩


end QGCT.Quantum.Universal
