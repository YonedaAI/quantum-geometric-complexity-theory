module

public import QGCT.Gap.Excess

/-!
# Strict singleton gap for the unrestricted De Morgan basis

The six-cycle restriction forces nine binary gates. A program of total
size at most nine would therefore be monotone. Three first forks are
then forced at the selectors. One selector alone needs two units of
excess fanout and the other two contribute at least one each. The total
budget is only three.

The matching ordinary upper bound and the two-copy run give ordinary
cost ten and optimal submodular price at most nineteen halves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

theorem positive_net_lower (P : Network) (ht : P.Trimmed seven) : 10 ≤ P.gates.card := by
  by_contra! hl
  have hk : P.gates.card ≤ 9 := by omega
  have he := marked_exact ht hk
  obtain ⟨a,ha,hs⟩ := mem_marked.mp (show (4 : Vertex) ∈ marked P by rw [he]; decide)
  obtain ⟨b,hb,hu⟩ := mem_marked.mp (show (5 : Vertex) ∈ marked P by rw [he]; decide)
  have hab : a ≠ b := by
    intro h
    subst b
    exact (by decide : (4 : Vertex) ≠ 5) (hs.unique ht hu)
  obtain ⟨_,_,_,h₄,h₅⟩ := degree_three
  have h₁ : a ∉ active P 3 :=
    fun h => h₄ (corridor_dominates ht hs.1.some (mem_active.mp h).2)
  have h₂ : b ∉ active P 3 :=
    fun h => h₅ (corridor_dominates ht hu.1.some (mem_active.mp h).2)
  have hm : insert a (insert b (active P 3)) ⊆ P.all :=
    insert_subset_iff.mpr ⟨(Net.mem_forks.mp ha).1,insert_subset_iff.mpr
      ⟨(Net.mem_forks.mp hb).1,filter_subset _ _⟩⟩
  have hsum := sum_le_sum_of_subset (f := P.excess) hm
  rw [sum_insert (by simp only [mem_insert,hab,h₁,or_self,not_false_eq_true]),
      sum_insert h₂] at hsum
  have ha' := Net.fork_excess ha
  have hb' := Net.fork_excess hb
  have h₃ := selector_excess ht hk
  have hv := (uses_all ht).budget
  rw [card_seven] at hv
  omega

theorem seven_program {k : ℕ} (p : Program signature 7 k) (h : seven ∈ available interpretation p) :
    10 ≤ k := by
  by_contra! hl
  have hb := seven_binary p h
  have hle := binary_le p
  obtain ⟨P,hp,hc⟩ := positive_program p (by omega)
  obtain ⟨Q,hq,hs⟩ := P.trim (hp _ h)
  have he := positive_net_lower Q hq
  omega

theorem seven_lower : 10 ≤ complexity interpretation (single seven) := by
  apply le_complexity_iff.mpr
  intro C hC
  exact seven_program C.program ⟨C.outputs 0,funext fun x => congrFun (hC x) 0⟩

theorem seven_complexity : complexity interpretation (single seven) = 10 :=
  Nat.le_antisymm seven_upper seven_lower

theorem seven_poolCost : poolCost {seven} = 10 := by
  rw [← batchCost_one,singleton_cost_one,seven_complexity]

theorem strict_singleton :
    complexity interpretation (single seven) = 10 ∧
      batchCost {seven} 2 ≤ 19 ∧ maximumPrice {seven} ≤ 19 / 2 ∧
      maximumPrice {seven} < (complexity interpretation (single seven) : ℝ) := by
  refine ⟨seven_complexity,seven_batch,seven_price,?_⟩
  rw [seven_complexity]
  norm_num
  linarith only [seven_price]

/-- Every integer-unit submodular price loses at least half a gate
after normalization, including denominators for which half a unit is
unrepresentable. -/
theorem seven_units {b : ℕ} (p : SubmodPrice 7 b) (hb : 0 < b) :
    2 * p.value {seven} ≤ 19 * b :=
  (price_le_batch p hb {seven} 2).trans (Nat.mul_le_mul_right b seven_batch)

end QGCT.Gap
