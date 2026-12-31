module

public import QGCT.Consistency.Transport

/-!
# Following a unique consumer

A set of wires starts at a designated input and has a single
exit. At any point where flipping that input changes the output,
an edge must cross this cut. If its only consumer is fixed,
the cut can be advanced by one wire.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def reads (D : Finset (Node n)) (v : Bit n) := D.filter fun g => v ∈ g.args

def wires (A : Finset (Fin n)) (D : Finset (Node n)) :=
  A.image primary ∪ D.image Node.out

structure Anchor (f : Bit n) (D : Finset (Node n)) (i : Fin n)
    (P : Finset (Bit n)) (v : Bit n) : Prop where
  signed : Signed f i v
  start : primary i ∈ P
  last : v ∈ P
  proper : f ∈ P → f = v
  exit : ∀ g ∈ D, g.out ∉ P → ∀ u ∈ g.args, u ∈ P → u = v

variable {P : Finset (Bit n)}

theorem origin (f : Bit n) (D : Finset (Node n)) (i : Fin n) :
    Anchor f D i {primary i} (primary i) :=
  ⟨Signed.input _ _,mem_singleton_self _,mem_singleton_self _,fun h => mem_singleton.mp h,
    fun _ _ _ _ _ h => mem_singleton.mp h⟩

theorem Anchor.crossing (h : Anchor f D i P v) (hf : f ∈ Span (basis n) D) (he : f ≠ v)
    (ha : Alters i x y) (hm : f x ≠ f y) :
    ∃ g ∈ reads D v, g.out ∉ P ∧ g.out x ≠ g.out y := by
  have hi (u) (hu : u ∈ basis n) (hn : u ∉ P) : u x = u y := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact ha.2 j (by rintro rfl; exact hn h.start)
  obtain ⟨g,hg,hp,hg',u,hu,hq⟩ := cut hf (fun he' => he (h.proper he')) hi hm
  exact ⟨g,mem_filter.mpr ⟨hg,(h.exit g hg hp u hu hq) ▸ hu⟩,hp,hg'⟩

theorem Anchor.advance (h : Anchor f D i P v) (hf : f ∈ Span (basis n) D) (he : f ≠ v)
    (ha : ∃ x, Active f i x) (hg : reads D v = {g}) :
    Anchor f D i (insert g.out P) g.out ∧ g.out ∉ P := by
  have hs (x y) (hx : Alters i x y) (hy : f x ≠ f y) : g.out ∉ P ∧ g.out x ≠ g.out y := by
    obtain ⟨b,hb,hu⟩ := h.crossing hf he hx hy
    rwa [show b = g from mem_singleton.mp (hg ▸ hb)] at hu
  obtain ⟨x,y,hx,hy⟩ := ha
  have hv := (mem_filter.mp (show g ∈ reads D v by simp [hg])).2
  refine ⟨⟨h.signed.advance hv (fun a b h₁ h₂ => (hs a b h₁ h₂).2),
    mem_insert_of_mem h.start,mem_insert_self _ _,
    fun h' => (mem_insert.mp h').resolve_right (fun hv => he (h.proper hv)),?_⟩,(hs x y hx hy).1⟩
  intro b hb hn u hu hh
  rcases mem_insert.mp hh with hh|hh
  · exact hh
  have hu' := h.exit b hb (fun hc => hn (mem_insert_of_mem hc)) u hu hh
  have hb' : b ∈ reads D v := mem_filter.mpr ⟨hb,hu' ▸ hu⟩
  rw [hg,mem_singleton] at hb'
  exact (hn (hb'.symm ▸ mem_insert_self _ _)).elim

theorem Anchor.exits (h : Anchor f D i P v) (hf : f ∈ Span (basis n) D) (he : f ≠ v)
    (ha : ∃ x, Active f i x) : (reads D v).Nonempty := by
  obtain ⟨x,y,hx,hy⟩ := ha
  obtain ⟨g,hg,_⟩ := h.crossing hf he hx hy
  exact ⟨g,hg⟩

end QGCT.Consistency.Pruning
