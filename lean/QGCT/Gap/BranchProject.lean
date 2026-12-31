module

public import QGCT.Gap.BranchFee

/-!
# Projecting one pool operation onto either cofactor

A fresh constant can be supplied after projection at no binary
cost. The cofactor of an intersection may be smaller than the
intersection of the cofactors. Free disposal suffices here.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S T : Pool (n+1)} {f g : BooleanFunction (n+1)}

def view (a : Bool) (A : State n) := A.map (side a)

@[simp] theorem view_single (a : Bool) (S : Pool (n+1)) :
    view a {S} = {side a S} := by simp [view]

@[simp] theorem view_add (a : Bool) (A B : State n) :
    view a (A+B) = view a A + view a B := by simp [view]

@[simp] theorem side_add (a : Bool) (S : Pool (n+1)) (f : BooleanFunction (n+1)) :
    side a (insert f S) = insert (cof a f) (side a S) := Set.image_insert_eq

@[simp] theorem side_empty (a : Bool) : side a (∅ : Pool (n+1)) = ∅ := Set.image_empty _

theorem co_seed (a : Bool) (n : ℕ) :
    Run (binRules n) {∅} {side a (inputs (n+1))} 0 := by
  refine ((weighted_seed_run binary n).trans (bin_free _ a)).trans (weighted_discard_run _ ?_)
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  induction i using Fin.cases with
  | zero => exact Set.mem_insert _ _
  | succ j => exact Set.mem_insert_of_mem _ ⟨j,funext fun x => by simp [cof,withBit]⟩

theorem co_exchange (a : Bool) (S T : Pool (n+1)) :
    Run (binRules n) ({side a S}+{side a T}) ({side a (S ∪ T)}+{side a (S ∩ T)}) 0 := by
  have he : side a (S ∪ T) = side a S ∪ side a T := Set.image_union _ _ _
  rw [he]
  exact (weighted_exchange_run binary _ _).trans
    ((Run.refl _).add (weighted_discard_run _ (Set.subset_inter
      (Set.image_mono Set.inter_subset_left) (Set.image_mono Set.inter_subset_right))))

theorem co_neg (a : Bool) (hf : f ∈ S) :
    Run (binRules n) {side a S} {side a (insert (neg f) S)} 0 := by
  rw [side_add]
  exact bin_neg (Set.mem_image_of_mem _ hf)

theorem co_flat_merge (a s : Bool) (hf : Flat a f) (hg : g ∈ S) :
    Run (binRules n) {side a S} {side a (insert (merge s f g) S)} 0 := by
  obtain ⟨b,hb⟩ := hf
  rw [side_add,merge_const s hb]
  split
  · exact bin_free _ _
  rw [Set.insert_eq_of_mem (show cof a g ∈ side a S from Set.mem_image_of_mem _ hg)]
  exact Run.refl _

theorem co_merge (a s : Bool) (hf : f ∈ S) (hg : g ∈ S) :
    Run (binRules n) {side a S} {side a (insert (merge s f g) S)} (1-loss a f g) := by
  unfold loss
  split
  · rename_i h
    rcases h with hu | hu
    · exact co_flat_merge _ _ hu hg
    rw [merge_comm]
    exact co_flat_merge _ _ hu hf
  rw [side_add]
  let v := fun i : Fin 2 => if i.val = 0 then cof a f else cof a g
  have hv : ∀ i, v i ∈ side a S := by
    intro i
    unfold v
    split <;> exact Set.mem_image_of_mem _ (by assumption)
  cases s
  · exact weighted_gate_run binary _ .and v hv
  exact weighted_gate_run binary _ .or v hv

end QGCT.Gap.Slices.Branch
