module

public import QGCT.Quantum.CliffTones

/-!
# The unique crossing out of the shortcut source color
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)}
    {d e : ℕ} {U V L M : Finset (Fin C.size)} {r t : Fin C.size} {B : Finset (Fin C.size)}
    {W : Finset (Fin C.size)} {F : Finset (Fin C.size)}

open scoped Classical

structure Elbow (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (T : Finset (Fin n)) (U V F : Finset (Fin C.size))
    (v q u g h : Fin C.size) (S : Finset (Fin n)) (b : Bool) (L M B W : Finset (Fin C.size)) :
    Prop extends D.Bent k P X Y T U V F v q u g h where
  colors : D.Tones k P X Y T U V F S b L M B W
  chosen : g ∈ L

namespace Elbow

variable (a : D.Elbow k P X Y T U V F v q u g h S b L M B W)

include a

lemma present : S.Nonempty := a.colors.touched _ (mem_union_left _ a.chosen)

lemma source : q ∈ V \ M := by
  refine mem_sdiff.mpr ⟨a.left,?_⟩
  intro hq
  obtain ⟨_,d⟩ := a.colors.droppable hq a.chosen a.bypass
  by_cases ht : (T \ S).Nonempty
  · have := (a.colors.joint a.present ht).2.1
    have := d.strict
    have := a.three
    omega
  have hm : M.card = 5 := by
    have h : V ⊆ M := by
      intro r hr
      by_contra hn
      exact ht (a.colors.other.touched _ (mem_union_right _ (mem_sdiff.mpr ⟨hr,hn⟩)))
    rw [Subset.antisymm a.colors.sites h,a.five]
  have he := a.colors.full_boundary hm
  have hs : S.card ≤ 6 := (card_le_card a.colors.chosen).trans a.label_cap
  have hf : B.card = 3 := he ▸ a.three
  exact d.equality (by omega) (he ▸ a.paired)

lemma remaining : (T \ S).Nonempty :=
  a.colors.other.touched _ (mem_union_right _ a.source)

lemma crossing :
    g ∈ Quad.extra D P Y (T \ S) (!b) (V \ M) W \
      Shade.distant D P Y (T \ S) (!b) U V (V \ M) W := by
  apply a.colors.other.cross (mem_union_right _ a.source) a.bypass
  exact notMem_union.mpr ⟨fun e => a.outside_inputs (a.colors.other.outer e) a.hg,
    notMem_union.mpr ⟨fun e => (mem_sdiff.mp e).2 a.chosen,
      fun e => disjoint_left.mp a.disjoint a.hg (mem_sdiff.mp e).1⟩⟩

lemma price : 2*(T \ S).card ≤ W.card + (V \ M).card + 2 := by
  have := (a.colors.joint a.present a.remaining).2.2
  have := a.three
  omega

lemma blocked (hr : r ∈ (U \ L) ∪ (V \ M)) (ht : t ∈ D.exits r) (hh : t ∈ M) :
    False := by
  have hv : t ∈ V := a.colors.sites hh
  have hn : t ∉ W ∪ ((U \ L) ∪ (V \ M)) := notMem_union.mpr
    ⟨fun e => a.below_clear hv (a.fresh (a.colors.other.outer e)),
      notMem_union.mpr ⟨fun e => disjoint_right.mp a.disjoint hv (mem_sdiff.mp e).1,
        fun e => (mem_sdiff.mp e).2 hh⟩⟩
  have eq := card_le_one.mp (a.colors.other.limit a.remaining a.price) _
    (a.colors.other.cross hr ht hn) _ a.crossing
  exact disjoint_left.mp a.disjoint a.hg (eq ▸ hv)

lemma terminal_color : v ∈ V \ M := mem_sdiff.mpr ⟨a.last,
  fun e => a.blocked (mem_union_right _ a.source) a.e₁ e⟩

lemma prior_color (hr : r ∈ M) (he : r ∈ D.exits t) : t ∈ L ∪ M := by
  rcases mem_union.mp (a.prior (a.colors.sites hr) he) with ht|ht
  · refine mem_union_left _ ?_
    by_contra h
    exact a.blocked (mem_union_left _ (mem_sdiff.mpr ⟨ht,h⟩)) he hr
  refine mem_union_right _ ?_
  by_contra h
  exact a.blocked (mem_union_right _ (mem_sdiff.mpr ⟨ht,h⟩)) he hr

end Elbow

end QGCT.Quantum.Residual.Frame
