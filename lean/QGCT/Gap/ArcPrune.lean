module

public import QGCT.Gap.ArcLinked

/-!
# Dropping the charge on a chosen root

Erasing the root from the paid tests weakens the price only
away from the target, provided the root is first in the order.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

variable {A : Screen n m} {P : Family A}

namespace Family

variable (P : Family A) (r : Fin m)

theorem erase_square (S T : Pool n) :
    ((P.paid (S ∪ T)).erase r).card + ((P.paid (S ∩ T)).erase r).card ≤
      ((P.paid S).erase r).card + ((P.paid T).erase r).card := by
  rw [← card_union_add_card_inter ((P.paid S).erase r) ((P.paid T).erase r),
    ← erase_union_distrib]
  refine Nat.add_le_add (card_le_card (erase_subset_erase _ ?_)) (card_le_card
    (subset_inter (erase_subset_erase _ (P.paid_mono Set.inter_subset_left))
      (erase_subset_erase _ (P.paid_mono Set.inter_subset_right))))
  intro i hi
  obtain ⟨f,hf,hu⟩ := mem_paid.mp hi
  exact mem_union.mpr (hf.imp (fun h => first h hu) (fun h => first h hu))

def pruned : SubmodPrice n 1 where
  value S := ((P.paid S).erase r).card + (P.outputs S).card
  mono _ _ e := Nat.add_le_add (card_le_card (erase_subset_erase _ (P.paid_mono e)))
    (card_le_card (P.outputs_mono e))
  free := by simp [P.paid_inputs,P.outputs_inputs]
  submod S T := by linarith only [P.erase_square r S T,P.outputs_square S T]
  step S o v hv := by
    have hg := P.price.step S o v hv
    change (P.paid _).card + (P.outputs _).card ≤
      (P.paid _).card + (P.outputs _).card + 1 at hg
    by_cases hr : r ∈ P.paid S
    · have hu := P.paid_mono (Set.subset_insert (applyGate o v) S) hr
      have := card_erase_add_one hr
      have := card_erase_add_one hu
      omega
    rw [erase_eq_of_notMem hr]
    exact (Nat.add_le_add_right card_erase_le _).trans hg

theorem pruned_free (hh : h ∉ P.select)
    (hs : ∀ i, i ≠ r → i ∈ A.active h → i ∈ P.paid S) :
    (P.pruned r).value (insert h S) ≤ (P.pruned r).value S := by
  apply Nat.add_le_add
  · apply card_le_card
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    apply mem_erase.mpr
    refine ⟨hne,?_⟩
    by_contra hn
    exact hn (hs _ hne (fresh (mem_sdiff.mpr ⟨hm,hn⟩)).1.1)
  simpa [fee,hh] using P.output_step S h

theorem pruned_full (hs : ∀ i, i ≠ r → i ∈ after A P.select) :
    Nat.card P.select + (m-1) ≤ (P.pruned r).value P.select := by
  have he : P.outputs P.select = P.select.toFinset := by simp [outputs]
  change _ ≤ ((P.paid _).erase r).card + (P.outputs _).card
  rw [after_eq,he,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card',Nat.add_comm]
  apply Nat.add_le_add_right
  have hl : univ.erase r ⊆ (after A P.select).erase r := by
    intro i hi
    have := (mem_erase.mp hi).1
    exact mem_erase.mpr ⟨this,hs _ this⟩
  simpa only [card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin] using card_le_card hl

end Family

end QGCT.Gap.Library.Arc
