module

public import QGCT.Catalog.Moves

/-!
# Four selected vertices suffice to transport a path

The connecting condition replaces every three-edge walk by a walk through
four selected intermediate vertices. Every selected table is then reachable
from a starting pool containing the masks. The same is true after adjoining
arbitrary additional tables.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

/-- A connecting walk with its four intermediate vertices in R. -/
def Bridge (Q : Family m) (R : Pool m) (f v : BooleanFunction m) :=
  ∃ a b c d, a ∈ R ∧ b ∈ R ∧ c ∈ R ∧ d ∈ R ∧
    Edge Q f a ∧ Edge Q a b ∧ Edge Q b c ∧ Edge Q c d ∧ Edge Q d v

def Linked (Q : Family m) (R : Pool m) :=
  ∀ f g u v, Edge Q f g → Edge Q g u → Edge Q u v → Bridge Q R f v

variable {R : Pool m}

theorem Bridge.push (h : Bridge Q R f v) (ha : ClosedInside S A) (hb : Ready Q A)
    (hr : R ⊆ S) (hf : f ∈ A) (hv : v ∈ S) : v ∈ A := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,e₁,e₂,e₃,e₄,e₅⟩ := h
  have ha' := ha.step (hr h₁) (e₁.next hb hf)
  have hb' := ha.step (hr h₂) (e₂.next hb ha')
  have hc' := ha.step (hr h₃) (e₃.next hb hb')
  have hd' := ha.step (hr h₄) (e₄.next hb hc')
  exact ha.step hv (e₅.next hb hd')

theorem Linked.neighbor (h : Linked Q R) (hn : ∅ ∈ Q) (f : BooleanFunction m) :
    ∃ g ∈ R, Edge Q f g := by
  obtain ⟨a,_,_,_,ha,_,_,_,he,_⟩ := h f f f f (loop hn f) (loop hn f) (loop hn f)
  exact ⟨a,ha,he⟩

theorem Linked.full (h : Linked Q R) (hn : ∅ ∈ Q) (hs : ∀ x, {x} ∈ Q)
    (hi : Internal B) (hb : Ready Q B) : FullInterval (B ∪ R) := by
  intro S hS
  have hbs := Set.subset_union_left.trans hS
  have hrs := Set.subset_union_right.trans hS
  refine ⟨hi.1.trans hbs, fun A ha => ?_⟩
  have hba := hi.2 A (ha.restrict hbs)
  have hm := hb.mono hba
  let T : Pool m := {f | ∀ g ∈ S, Edge Q f g → g ∈ A}
  have hz : bit ∅ ∈ T := fun _ hg he => ha.step hg (he.next hm (hm ∅ hn).1)
  have ht : ∀ {f g}, Edge Q f g → f ∈ T → g ∈ T := by
    intro f g he hf v hv hgv
    obtain ⟨u,hu,hfu⟩ := h.neighbor hn f
    have hu' := hf u (hrs hu) hfu
    exact (h u f g v hfu.reverse he hgv).push ha hm hrs hu' hv
  exact fun f hf => reach hs hz ht f f hf (loop hn f)

end Moves

end QGCT.Catalog
