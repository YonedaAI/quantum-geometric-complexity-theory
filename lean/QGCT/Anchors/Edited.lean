module

public import QGCT.Anchors.Transfer

/-!
# The same measured color survives changes to both the label and shorter answers
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Anchors

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

namespace Bundle

variable {s : ℕ} {g : Word → Bool}
  (B : Bundle f d s) (E : Finset Word)

theorem preserves {answer : Bool → Bool} (h :
    ∀ x, x.length = span d → x ∉ E → g x = answer (f x)) :
    ∀ i ∈ B.spared E, g (source (B.pos i)) = answer B.color ∧
      g (source (B.neg i)) = answer B.color := by
  intro i hi
  have hx : source (B.pos i) ∉ E := B.untouched hi (.inl ⟨links d,rfl⟩)
  have hy : source (B.neg i) ∉ E := B.untouched hi (.inr ⟨links d,rfl⟩)
  rw [h _ (source_size _) hx,h _ (source_size _) hy,B.on,B.off]
  exact ⟨rfl,rfl⟩

theorem survivors {answer : Bool → Bool}
    (h : ∀ x, x.length = span d → x ∉ E → g x = answer (f x))
    {t : ℕ} (ht : t + E.card ≤ s) :
    ∃ C : Bundle g d t, C.color = answer B.color ∧
      ∀ i, ∃ j ∈ B.spared E, C.pos i = B.pos j ∧ C.neg i = B.neg j := by
  have hc := B.count E
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t) ≤ Fintype.card ↥(B.spared E) by
      rw [Fintype.card_fin,Fintype.card_coe]; omega)
  let a (i : Fin t) := (u i).val
  have ha : Function.Injective a := Subtype.val_injective.comp u.injective
  have hl := B.preserves E h
  exact ⟨⟨answer B.color,B.pos ∘ a,B.neg ∘ a,B.pos_inj.comp ha,B.neg_inj.comp ha,
    fun i => B.yes (a i),fun i => B.no (a i),fun i => (hl _ (u i).property).1,
    fun i => (hl _ (u i).property).2,fun i => B.edge (a i)⟩,
    rfl,fun i => ⟨a i,(u i).property,rfl,rfl⟩⟩

end Bundle
end QGCT.Anchors
