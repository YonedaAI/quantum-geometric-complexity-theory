module

public import QGCT.Gap.GuardDropBatch

/-!
# The comparison pair preserves the entire batch gap

The lower comparison becomes constant under pinning and
the upper comparison still varies. These are separate
coverage events. The exact cost increase is two per copy
at every batch size and two for the maximal price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

open QGCT.Gap.PairTests.Isolation.Xor (Moves)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}


theorem pin_agree (s : BitString r) :
    Drop.Agree (Xor.pin false) (Xor.pin false s) (Xor.pin true s) := by
  intro i hi
  cases i using Fin.cases with
  | zero => exact (hi (Xor.source_flat _)).elim
  | succ i => simp [Xor.pin]

theorem compare_credits (hg : ¬Static g) (ha : g a = false) (U : Pool r) :
    2 ≤ (Drop.credits (Xor.pin false) (Xor.pin false a) (Xor.pin true a)
      (insert (low g) (sides g U))).card := by
  have hs : Set.EqOn (high g) (high g) (full (low g)).zeros := Set.eqOn_refl _ _
  let D := Drop.credits (Xor.pin false) (Xor.pin false a) (Xor.pin true a)
    (insert (low g) (sides g U))
  have hl : some (low g) ∈ D :=
    Drop.mem_credits.mpr ⟨_,Set.mem_insert _ _,rfl,
      by intro s; simp,low_live hg,low_external hg⟩
  have hh : none ∈ D := Drop.mem_credits.mpr ⟨_,
    Set.mem_insert_of_mem _ (Set.mem_insert _ _),high_not_flat hg hs,high_moves ha hs⟩
  have hd : {some (low g),none} ⊆ D := insert_subset hl (singleton_subset_iff.mpr hh)
  have hc := card_le_card hd
  rwa [card_pair (by simp)] at hc

theorem compare_kept (hg : ¬Static g) (U : Pool r) :
    insert g U ⊆ Drop.kept (Xor.pin false) (insert (low g) (sides g U)) := by
  refine Set.insert_subset ?_ ?_
  · have hs : Set.EqOn (high g) (high g) (full (low g)).zeros := Set.eqOn_refl _ _
    exact ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert _ _),Or.inl (high_not_flat hg hs),
      high_restrict hs⟩
  intro u hu
  have he : (u ∘ Fin.tail) ∘ Xor.pin false = u := by funext s; simp [Xor.pin]
  refine ⟨_,Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩),?_,he⟩
  by_cases h : Static u
  · obtain ⟨c,rfl⟩ := h
    exact Or.inr ⟨c,rfl⟩
  exact Or.inl fun hf => h ⟨u (Fin.tail (Xor.pin false (ground r))),he.symm.trans (funext hf)⟩

theorem compare_batch_eq (hg : ¬Static g) (U : Pool r) (N : ℕ) :
    batchCost (insert (low g) (sides g U)) N = batchCost (insert g U) N + N*2 := by
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  exact le_antisymm (compare_batch g U N)
    ((Nat.add_le_add (Slices.Lift.batch_mono (compare_kept hg U) _)
      (Nat.mul_le_mul_left N (compare_credits hg ha U))).trans
      (Drop.batch (Xor.pin_minor false) (pin_agree a) _ _))

theorem compare_price_eq (hg : ¬Static g) (U : Pool r) :
    maximumPrice (insert (low g) (sides g U)) = maximumPrice (insert g U) + 2 := by
  obtain ⟨a,ha⟩ := nonstatic_values hg false
  apply le_antisymm (compare_price g U)
  apply le_trans _ (Drop.price (Xor.pin_minor false) (pin_agree a) _)
  exact add_le_add (maximum_relative ((compare_kept hg U).trans Set.subset_union_right))
    (by exact_mod_cast compare_credits hg ha U)

end QGCT.Gap.PairTests.Isolation.Guard
