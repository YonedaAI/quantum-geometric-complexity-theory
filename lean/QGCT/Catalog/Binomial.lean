module

public import QGCT.Catalog.HalfSize
public import QGCT.Catalog.Saturation
public import Mathlib.Data.Finset.Powerset

/-!
# Binomial bounds on the semantic catalog

Every d-element choice outside a full interval base yields a distinct
maximal pool at the budget obtained by adding d. Conversely a maximal
pool is completely specified by its noninput functions.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

theorem function_count (m : ℕ) : Nat.card (BooleanFunction m) = 2 ^ (2 ^ m) := by
  rw [Nat.card_eq_fintype_card]
  simp [BooleanFunction,BitString]

theorem FullInterval.binomial {B : Pool m} (h : FullInterval B) (d : ℕ) :
    (2 ^ (2 ^ m) - B.ncard).choose d ≤ Fintype.card (Peak m (poolCost B + d)) := by
  let T := Bᶜ.toFinset.powersetCard d
  have hd (t : T) : Disjoint B (t.val : Pool m) := by
    apply Set.subset_compl_iff_disjoint_left.mp
    exact fun _ hx => Set.mem_toFinset.mp ((Finset.mem_powersetCard.mp t.property).1 hx)
  have he (t : T) : ∃ P : Peak m (poolCost B + d), P.val = B ∪ (t.val : Pool m) := by
    have hc : (B ∪ (t.val : Pool m)).ncard = m + (poolCost B + d) := by
      rw [Set.ncard_union_eq (hd t),Set.ncard_coe_finset,
        (Finset.mem_powersetCard.mp t.property).2,← h.cost Set.Subset.rfl,Nat.add_assoc]
    apply Peak.of_full _ hc
    have ht := h.cost (Set.subset_union_left (s := B) (t := (t.val : Pool m)))
    rw [hc] at ht
    exact Nat.le_of_add_le_add_left ht.le
  choose E hE using he
  have hE' : Function.Injective E := by
    intro a b hab
    have ht : B ∪ (a.val : Pool m) = B ∪ (b.val : Pool m) :=
      (hE a).symm.trans ((congrArg Subtype.val hab).trans (hE b))
    have hu := congrArg (fun U : Pool m => U \ B) ht
    rw [Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp (hd a)).le,
      Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp (hd b)).le] at hu
    exact Subtype.ext (Finset.coe_injective hu)
  have ht := Fintype.card_le_of_injective E hE'
  rwa [Fintype.card_coe, show T = Bᶜ.toFinset.powersetCard d by rfl,
    Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card', Set.ncard_compl, function_count] at ht

theorem binomial_upper (m r : ℕ) :
    Fintype.card (Peak m r) ≤ (2^(2^m)-m).choose (min r (2^(2^m)-m)) := by
  let T := (inputs (U := Bool) m)ᶜ.toFinset.powersetCard (min r (2^(2^m)-m))
  let E (P : Peak m r) : T :=
    ⟨(P.val \ inputs m).toFinset, Finset.mem_powersetCard.mpr ⟨
      Set.toFinset_subset_toFinset.mpr (fun _ hx => hx.2), by
        rw [← Set.ncard_eq_toFinset_card', Set.ncard_sdiff P.inputs_subset,P.card,inputs_card]
        omega⟩⟩
  have he : Function.Injective E := by
    intro P Q hpq
    have hv := congrArg (fun x : T => (x.val : Pool m)) hpq
    simp only [E,Set.coe_toFinset] at hv
    have hu := congrArg (fun U : Pool m => U ∪ inputs m) hv
    rw [Set.sdiff_union_of_subset P.inputs_subset,Set.sdiff_union_of_subset Q.inputs_subset] at hu
    exact Subtype.ext hu
  have ht := Fintype.card_le_of_injective E he
  unfold T at ht
  rwa [Fintype.card_coe,Finset.card_powersetCard,← Set.ncard_eq_toFinset_card',
    Set.ncard_compl, function_count, inputs_card] at ht

end QGCT.Catalog
