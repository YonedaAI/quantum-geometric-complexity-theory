module

public import QGCT.Gap.SevenSmall

/-!
# Three negated inputs for two visible gates

The three negative literals are self-dual. Their joint descent
rank is the sum of the three corresponding input bits. Two visible
gates suffice when free two-row insertions are allowed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {S : Pool n} {x y : BitString n}

def negative (i : Fin n) : BooleanFunction n := fun x => !(x i)

def triple (i j k : Fin n) : Pool n := inputs n ∪ {negative i,negative j,negative k}

theorem negative_equal {i : Fin n} (h : precedes S x y) (hxy : x ≤ y) (hi : negative i ∈ S) :
    x i = y i := by
  have hu := h _ hi
  have hl := Bool.le_iff_imp.mp (hxy i)
  cases hx : x i <;> cases hy : y i <;> simp [negative,hx,hy] at hu hl ⊢

theorem triple_precedes {i j k : Fin n} (h : precedes (triple i j k) x y) :
    x ≤ y ∧ x i = y i ∧ x j = y j ∧ x k = y k := by
  have hl := h.le (show inputs n ⊆ triple i j k from Set.subset_union_left)
  exact ⟨hl,negative_equal h hl (by simp [triple]),negative_equal h hl (by simp [triple]),
    negative_equal h hl (by simp [triple])⟩

theorem triple_dual (i j k : Fin n) : DualPool (triple i j k) := by
  intro f hf
  rcases hf with h | h
  · exact dual_inputs n f h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl <;> intro x <;> rfl

theorem triple_cost (i j k : Fin n) : profileCost 2 (triple i j k) ≤ 2 := by
  rw [dual_exact (triple_dual _ _ _),inversions,Nat.clog_le_iff_le_pow (by decide)]
  suffices h : decrease (panel (triple i j k)) ≤ 3 by omega
  let r := fun x : BitString n => (x i).toNat+(x j).toNat+(x k).toNat
  have ht {x y : BitString n} (h : x ≤ y) (a : Fin n) : (x a).toNat ≤ (y a).toNat := by
    have he := Bool.le_iff_imp.mp (h a)
    cases hx : x a <;> cases hy : y a <;> simp [hx,hy] at he ⊢
  apply decrease_le_of_descentRank (rank := r)
  · constructor
    · intro x y h
      exact Nat.add_le_add (Nat.add_le_add (ht h i) (ht h j)) (ht h k)
    intro x y h he
    change x ≤ y at h
    have h₁ := ht h i
    have h₂ := ht h j
    have h₃ := ht h k
    unfold r at he
    have hg (a : Fin n) (hh : (x a).toNat = (y a).toNat) : negative a x = negative a y := by
      unfold negative
      cases hx : x a <;> cases hy : y a <;> simp [hx,hy] at hh ⊢
    apply panel_le.mpr
    intro f hf
    rcases hf with ⟨a,rfl⟩ | hf
    · exact Bool.le_iff_imp.mp (h a)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · rw [hg i (by omega)]
      exact id
    · rw [hg j (by omega)]
      exact id
    rw [hg k (by omega)]
    exact id
  intro x
  unfold r
  have := Bool.toNat_le (x i)
  have := Bool.toNat_le (x j)
  have := Bool.toNat_le (x k)
  omega

end QGCT.Gap.Slices
