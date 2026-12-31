module

public import QGCT.Catalog.Connected
public import QGCT.Catalog.Global
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting all full available pools

Every internally realizable pool is maximal at its own budget. Summing
over budget layers therefore bounds the total number of such pools by
the number of layers times the maximum menu length. Conversely the
connecting-walk construction maps many subsets into full pools with
only the initially forced bits lost.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

abbrev State (m : ℕ) := {S : Pool m // Internal S}

theorem state_layer (U : State m) :
    ∃ i : Fin ((2^(2^m)-m)+1), ∃ P : Peak m i.val, P.val = U.val := by
  have h : poolCost U.val ≤ 2^(2^m)-m := by
    have := Set.ncard_le_card U.val
    rw [function_count,← U.property.cost] at this
    omega
  exact ⟨⟨_,Nat.lt_succ_of_le h⟩,Peak.of_full le_rfl U.property.cost.symm⟩

theorem state_upper {R : ℕ} (hm : 0 < m) (hr : 2^(2^m)-m ≤ R) :
    Fintype.card (State m) ≤ 2 ^ (menuWidth m R + 2^m) := by
  let J := Fin ((2^(2^m)-m)+1)
  choose i P he using fun U : State m => state_layer U
  let E (U : State m) : Σ j : J, Peak m j.val := ⟨i U,P U⟩
  have hu : Function.Injective E := by
    intro U V h
    exact Subtype.ext ((he U).symm.trans
      ((congrArg (fun x : Σ j : J, Peak m j.val => x.2.val) h).trans (he V)))
  refine (Fintype.card_le_of_injective E hu).trans ?_
  rw [Fintype.card_sigma]
  refine (Finset.sum_le_sum (g := fun _ => 2 ^ menuWidth m R) ?_).trans ?_
  · intro j _
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    change width m j.val ≤ menuWidth m R
    by_cases h : j.val < R
    · exact width_le_menu m (⟨j.val,h⟩ : Fin R)
    rw [width_zero (by omega : 2^(2^m) ≤ m + j.val)]
    exact Nat.zero_le _
  rw [Finset.sum_const_nat (m := 2 ^ menuWidth m R) (by intros; rfl),
    Finset.card_univ, Fintype.card_fin,Nat.pow_add,Nat.mul_comm]
  have hu : m ≤ 2^(2^m) := (Nat.lt_two_pow_self (n := m)).le.trans Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul_left _ (by omega)

namespace Moves

theorem state_lower {Q : Family m} {B : Pool m}
    (h : Rich Q k) (hk : 12 * (4*2^m+1) ≤ k) (hn : ∅ ∈ Q) (hs : ∀ x, {x} ∈ Q)
    (hi : Internal B) (hb : Ready Q B) :
    2 ^ (2^(2^m)) ≤ 2 * (Fintype.card (State m) * 2 ^ B.ncard) := by
  let E (R : {S : Pool m // Linked Q S}) : State m × Set B :=
    (⟨B ∪ R.val,R.property.full hn hs hi hb _ Set.Subset.rfl⟩,{x | x.val ∈ R.val})
  have he : Function.Injective E := by
    intro R T hrt
    obtain ⟨hu,ht⟩ := Prod.mk.inj hrt
    apply Subtype.ext
    ext f
    by_cases hf : f ∈ B
    · exact Set.ext_iff.mp ht (⟨f,hf⟩ : B)
    have he' : B ∪ R.val = B ∪ T.val := congrArg Subtype.val hu
    simpa only [Set.mem_union,hf,false_or] using Set.ext_iff.mp he' f
  have hc := Fintype.card_le_of_injective E he
  have hh : Fintype.card B = B.ncard := Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq B)
  rw [Fintype.card_prod,Fintype.card_set,hh] at hc
  have hv := linked_count h hk
  change Fintype.card (Set (BooleanFunction m)) ≤ _ at hv
  rw [Fintype.card_set] at hv
  have hf : Fintype.card (BooleanFunction m) = 2^(2^m) :=
    Nat.card_eq_fintype_card.symm.trans (function_count m)
  rw [hf] at hv
  exact hv.trans (Nat.mul_le_mul_left _ hc)

theorem menu_bound {Q : Family m} {B : Pool m}
    (h : Rich Q k) (hk : 12 * (4*2^m+1) ≤ k) (hn : ∅ ∈ Q) (hs : ∀ x, {x} ∈ Q)
    (hi : Internal B) (hb : Ready Q B) {R : ℕ} (hm : 0 < m) (hr : 2^(2^m)-m ≤ R) :
    2^(2^m) ≤ menuWidth m R + 2^m + B.ncard + 1 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_succ,Nat.mul_comm (2^(_+_)),Nat.pow_add]
  exact (state_lower h hk hn hs hi hb).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (state_upper hm hr)))

end Moves

end QGCT.Catalog
