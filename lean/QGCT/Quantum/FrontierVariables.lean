module

public import QGCT.Quantum.FrontierLayers

/-!
# Recovering ordinary variables

A raw label outside the assigned set and away from the third layer
has four open forward steps. It is either ordinary or a single reader.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus QGCT.Quantum.Localize

namespace QGCT.Quantum.Frontier

open QGCT.BooleanSemantics

variable {m d : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {w : Wire (m*m) C.size}

lemma split_off {i} (hi : i ∈ arcInputs m) (hu : i ∉ used A)
    (hs : Safe A 3 (.input i)) (hf : Safe A 4 (.input i) ∨ ¬Brief.Fused C (arcInputs m) 3 i) :
    i ∈ labels A ∪ Bridge.singles C := by
  by_cases ht : i ∈ Bridge.singles C
  · exact mem_union_right _ ht
  refine mem_union_left _ (mem_labels.mpr ⟨hi,hu,hs,hf,?_⟩)
  by_contra! he
  refine ht (mem_filter.mpr ⟨hi,?_⟩)
  intro p q hp hq
  have hp' := slot_in (C:=C) p
  have hq' := slot_in (C:=C) q
  rw [hp] at hp'
  rw [hq] at hq'
  exact Classical.byContradiction fun h => he _ _ h hp' hq'

theorem variable_count (hn : Normal C) (A : Finset (Gain C (arcInputs m))) :
    m*(m-1) ≤ (labels A).card+(Bridge.singles C).card+(used A).card+
      12*(spent A).card+16*(extra A).card+8*(Bridge.unary C).card+16 := by
  let B := labels A ∪ Bridge.singles C
  have hd : (arcInputs m \ (B ∪ used A)).card ≤ (layer A 3).card := by
    apply card_le_card_of_injOn Wire.input _ (fun _ _ _ _ e => Wire.input.inj e)
    intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    have hh := notMem_union.mp h'
    by_contra he
    have hs := safe_input hh.2 he
    exact hh.1 (split_off h hh.2 hs.before (Or.inl hs))
  have he : (arcInputs m).card ≤ (arcInputs m \ (B ∪ used A)).card +
      (B ∪ used A).card := card_le_card_sdiff_add_card
  rw [card_arcInputs] at he
  have hb : B.card ≤ (labels A).card+(Bridge.singles C).card := card_union_le _ _
  have := card_union_le B (used A)
  have := layer_count A 3
  have := incoming_count A
  have hs : (leftovers A).card ≤ (Bridge.unary C).card := card_le_card sdiff_subset
  have := exposure hn A
  omega

end QGCT.Quantum.Frontier
