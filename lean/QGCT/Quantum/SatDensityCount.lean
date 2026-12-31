module

public import QGCT.Quantum.SatDensityBase

/-!
# Counting preimages of a split variable name

Once the cut and its two parts are fixed, every name of the repaired
set outside four exceptions is compulsory. The reassembled name is
the only possible addition. Coincidences among these five names only
decrease the number of choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Quantum.SatEntropy

theorem repair_count {n : ℕ} {U V : Finset (Finset ℕ)}
    (h : ∀ S ∈ U, ∃ T ∈ V, Repair n S T) (ht : ∀ T ∈ V, T.card ≤ n) :
    U.card ≤ V.card * (32 * (n+1)^3) := by
  let parts (T : Finset ℕ) := range (n+1) ×ˢ (insert 0 T ×ˢ insert 0 T)
  let extras (a b : ℕ) : Finset ℕ := {0,1,a,b}
  let choices (T : Finset ℕ) (p : ℕ × ℕ × ℕ) :=
    let D := extras p.2.1 p.2.2
    (insert (p.2.1 + 2^p.1*p.2.2) D).powerset.image fun R => (T \ D) ∪ R
  let pool (T : Finset ℕ) := (parts T).biUnion (choices T)
  have cover : U ⊆ V.biUnion pool := by
    intro S hs
    obtain ⟨T,hT,k,hk,a,ha,b,hb,hs',ht'⟩ := h S hs
    refine mem_biUnion.mpr ⟨T,hT,mem_biUnion.mpr ⟨(k,a,b),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hk),mem_product.mpr ⟨ha,hb⟩⟩,?_⟩⟩
    let D := extras a b
    have fixed : T \ D ⊆ S := by
      intro v hv
      obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
      have hh := ht' hv
      simp only [D,extras,mem_insert,mem_singleton] at hn hh
      tauto
    refine mem_image.mpr ⟨S \ (T \ D),mem_powerset.mpr ?_,union_sdiff_of_subset fixed⟩
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    rcases mem_insert.mp (hs' hv) with he | hv
    · exact mem_insert.mpr (Or.inl he)
    exact mem_insert.mpr (Or.inr (of_not_not fun hd => hn (mem_sdiff.mpr ⟨hv,hd⟩)))
  have few (T : Finset ℕ) (p : ℕ × ℕ × ℕ) : (choices T p).card ≤ 32 := by
    have hd : (extras p.2.1 p.2.2).card ≤ 4 := by
      unfold extras
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    refine card_image_le.trans ?_
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      ((card_insert_le _ _).trans (Nat.succ_le_succ hd) : _ ≤ 5)
  have count (T : Finset ℕ) (hT : T ∈ V) : (pool T).card ≤ 32 * (n+1)^3 := by
    have hi : (insert 0 T).card ≤ n+1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ (ht _ hT))
    refine card_biUnion_le.trans ((sum_le_sum fun p _ => few T p).trans ?_)
    simp only [sum_const,smul_eq_mul,parts,card_product,card_range]
    calc
      _ ≤ ((n+1)*((n+1)*(n+1)))*32 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hi hi))
      _ = _ := by ring
  refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum count).trans_eq ?_))
  rw [sum_const,smul_eq_mul]

end QGCT.Quantum.SatEntropy
