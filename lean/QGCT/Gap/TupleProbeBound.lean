module

public import QGCT.Gap.TupleProbeLabels

/-!
# An address bound on the surcharge

Each label can supply an old truth table or a first varying
record. Beyond these services a gate can contribute at most
one first meeting. Thus its surcharge is at most the number
of labels served.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Probe

open PairTests.Isolation (Static)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}
  {U V W : Pool (n+(k+1))} {x y z : BooleanFunction (n+(k+1))}
  {i j : Fin (k+1)} {c t : ℕ}

variable {o : Op} {w : Fin (signature.Arity o) → BooleanFunction (n+(k+1))}

theorem table_growth (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :
    (images (insert z U)).ncard ≤ (images U).ncard + (newTables U z).card := by
  let p := fun i : Fin (k+1) => z ∘ pin n (mark i)
  have hi : images (insert z U) \ images U ⊆ p '' (newTables U z : Set (Fin (k+1))) := by
    rintro _ ⟨⟨i,x,hx,hl,rfl⟩,hn⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨i,mem_newTables.mpr ⟨hl,hn⟩,rfl⟩
    exact (hn ⟨i,Cut.projection hx hl⟩).elim
  have hm := images_mono (Set.subset_insert z U)
  have hh := (Set.ncard_mono hi).trans Set.ncard_image_le
  rw [Set.ncard_sdiff hm,Set.ncard_coe_finset] at hh
  omega

theorem mark_growth (U : Pool (n+(k+1))) (z : BooleanFunction (n+(k+1))) :
    (marks (insert z U)).card ≤
      (marks U).card + (newMarks U z true).card + (newMarks U z false).card := by
  let L b := (newMarks U z b).image (fun i => (i,b))
  have hi : marks (insert z U) \ marks U ⊆ L true ∪ L false := by
    rintro ⟨i,b⟩ h
    obtain ⟨hh,hn⟩ := mem_sdiff.mp h
    obtain ⟨x,hx,hr⟩ := mem_marks.mp hh
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · have hm : (i,b) ∈ L b := mem_image_of_mem _ (mem_newMarks.mpr ⟨hr,hn⟩)
      cases b
      · exact mem_union_right _ hm
      exact mem_union_left _ hm
    exact (hn (mem_marks.mpr ⟨_,hx,hr⟩)).elim
  have hh := ((card_le_card hi).trans (card_union_le _ _)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [card_sdiff_of_subset (marks_mono (Set.subset_insert z U))] at hh
  omega

theorem volume_growth (hw : ∀ i, w i ∈ U) :
    volume (insert (applyGate o w) U) ≤ volume U + (tasks U (applyGate o w)).card +
      (newMarks U (applyGate o w) false).card := by
  unfold tasks volume
  rw [card_union_of_disjoint (disjoint_labels hw)]
  have := table_growth U (applyGate o w)
  have := mark_growth U (applyGate o w)
  omega

theorem local_bound (hw : ∀ i, w i ∈ U) :
    excess U (applyGate o w) ≤ (tasks U (applyGate o w)).card := by
  have := volume_growth hw
  have := joins_le_one hw
  unfold excess toll
  omega

theorem cost_bound (hw : ∀ i, w i ∈ U) : excess U (applyGate o w) ≤ k+1 := by
  apply (local_bound hw).trans
  simpa using card_le_univ (tasks U (applyGate o w))


end Probe

end QGCT.Gap.Tuple
