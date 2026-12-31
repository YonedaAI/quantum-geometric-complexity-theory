module

public import QGCT.Quantum.FrontierRatio

/-!
# Three open steps suffice outside a linear-size exceptional set

A fourth step was required only when two labels pass through a pair
of short arms and then enter the same final wire. The global support
of the earliest such gate excludes all but 8m+8 short labels.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Cone QGCT.Quantum.Cone.Dominator QGCT.Quantum.Surplus

namespace QGCT.Quantum.Brief

open QGCT.BooleanSemantics

variable {m d : ℕ} {C : Circuit signature (m*m) 1}
  {A : Finset (Gain C (arcInputs m))} {g h : Fin C.size} {w : Wire (m*m) C.size}

open QGCT.Quantum.Frontier

theorem variable_count (hn : Normal C) (A : Finset (Gain C (arcInputs m)))
    (hm : 30 ≤ m) (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    m*(m-1) ≤ (labels A).card+(Bridge.singles C).card+(used A).card+
      6*(spent A).card+8*(extra A).card+4*(leftovers A).card+8*m+16 := by
  let B := labels A ∪ Bridge.singles C
  let L := fused C (arcInputs m) 3
  have hd : (arcInputs m \ (B ∪ used A ∪ L)).card ≤ (layer A 2).card := by
    apply card_le_card_of_injOn Wire.input _ (fun _ _ _ _ e => Wire.input.inj e)
    intro i hi
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    obtain ⟨hh,hl⟩ := notMem_union.mp h'
    obtain ⟨hb,hu⟩ := notMem_union.mp hh
    by_contra he
    apply hb
    exact split_off h hu (safe_input hu he) (Or.inr (fun hf => hl (mem_fused.mpr ⟨h,hf⟩)))
  have he : (arcInputs m).card ≤ (arcInputs m \ (B ∪ used A ∪ L)).card +
      (B ∪ used A ∪ L).card := card_le_card_sdiff_add_card
  rw [card_arcInputs] at he
  have hb : B.card ≤ (labels A).card+(Bridge.singles C).card := card_union_le _ _
  have hl : L.card ≤ 8*m+2^3 := hamiltonian_fused hm hc 3
  have := card_union_le B (used A)
  have := card_union_le (B ∪ used A) L
  have := layer_count A 2
  have := incoming_count A
  have := exposure hn A
  omega

theorem structure_count (f : Rigid A) (hm : 30 ≤ m)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    10*(m*(m-1)) ≤ 3*C.size+10*(Bridge.singles C).card+
      419*(A.card+(extra A).card+(leftovers A).card)+80*m+160 := by
  have he : (spent A).card ≤ (obstacle A).card :=
    card_le_card (show spent A ⊆ obstacle A from subset_union_right)
  have := slot_price f
  have := Brief.variable_count f.normal A hm hc
  have := f.bounds
  omega

end QGCT.Quantum.Brief
