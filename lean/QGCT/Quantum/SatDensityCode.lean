module

public import QGCT.Quantum.SatDensityUnits

/-!
# Short codes for finite variable sets

A delimited name costs twice its bit length plus one. Four copies of
this cost leave seven bits to spare in the unit clause budget. For
nonempty supports this saves the extra bit usually needed to bound
the union of all shorter word lengths.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Cslib Cslib.Encoding
open scoped Classical

namespace QGCT.Quantum.SatEntropy

theorem budgetSets_quarter (n : ℕ) : (budgetSets n).card ≤ 2^((n-3)/4) := by
  have code (S : Finset ℕ) : ∃ l : List ℕ, l.toFinset = S ∧
      4*(encList encNat l).length + 7*S.card = weightOf S := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [weightOf]⟩
    | @insert v S hv ih =>
      obtain ⟨l,he,hc⟩ := ih
      refine ⟨v::l,by simp [he],?_⟩
      rw [encList_cons,List.length_append,length_delimit,Encoding.encNat_apply,
        Nat.size_eq_bits_len,card_insert_of_notMem hv,weightOf,sum_insert hv,unitCost]
      unfold weightOf at hc
      omega
  choose l hl hc using code
  let entry (S : Finset ℕ) := encList encNat (l S)
  have inj : Function.Injective entry := by
    intro S T he
    exact (hl S).symm.trans ((congrArg List.toFinset
      ((encList encNat).injective he)).trans (hl T))
  let words (k : ℕ) := univ.image (fun x : BitString k => List.ofFn x)
  let m := (n-3)/4
  have cover : (budgetSets n).image entry ⊆ insert [] ((range m).biUnion words) := by
    intro w hw
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hw
    have he : 4*(entry S).length + 7*S.card ≤ n :=
      (hc S).trans_le (mem_budgetSets.mp hS)
    by_cases hz : S = ∅
    · subst S
      have ht := hc ∅
      change 4*(entry ∅).length + 7*(∅ : Finset ℕ).card = weightOf ∅ at ht
      simp only [card_empty,weightOf,sum_empty] at ht
      exact mem_insert.mpr (Or.inl (List.length_eq_zero_iff.mp (by omega)))
    have hs := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
    refine mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨(entry S).length,
      mem_range.mpr (by unfold m; omega),?_⟩))
    exact mem_image.mpr ⟨(entry S).get,mem_univ _,List.ofFn_get _⟩
  have count (k : ℕ) : (words k).card ≤ 2^k := by
    exact card_image_le.trans_eq (by simp [BitString])
  have total (k : ℕ) : (∑ i ∈ range k, 2^i) + 1 = (2:ℕ)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; omega
  rw [← card_image_of_injective _ inj]
  refine (card_le_card cover).trans ((card_insert_le _ _).trans ?_)
  exact (Nat.add_le_add_right (card_biUnion_le.trans (sum_le_sum fun i _ => count i)) 1).trans_eq
    (total m)

theorem budgetSets_bound (n : ℕ) : (budgetSets n).card ≤ 2^(n+1) :=
  (budgetSets_quarter n).trans (Nat.pow_le_pow_right (by decide) (by omega))

end QGCT.Quantum.SatEntropy
