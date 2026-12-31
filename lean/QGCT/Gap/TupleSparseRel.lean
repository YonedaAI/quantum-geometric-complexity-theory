module

public import QGCT.Gap.TupleSparseSeparate

/-!
# Composing simultaneous batch bounds

A fixed affine overhead for all batch sizes immediately
bounds ordinary shared complexity and the maximum normalized
price. Postprocessing the outputs charges the sum of the
individual budgets, without repeating the old pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Slices.Lift (Post ports ports_available batch_mono)
open Voting (batch_substitution range_cost)
open Filter

variable {ι : Type} [Fintype ι] {U : Pool m} {W : Pool d} {a b c e : ℕ}

def Bound (S : Pool n) (U : Pool m) (a b : ℕ) :=
  ∀ N, batchCost S N ≤ a * batchCost U N + N*b

theorem Bound.cost (h : Bound S U a b) : poolCost S ≤ a * poolCost U + b := by
  simpa only [batchCost_one,one_mul] using h 1

theorem Bound.price (h : Bound S U a b) :
    maximumPrice S ≤ a * maximumPrice U + b := by
  apply le_of_tendsto_of_tendsto (average_tendsto_price S)
    ((tendsto_const_nhds.mul (average_tendsto_price U)).add tendsto_const_nhds)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  change (batchCost S N:ℝ) / N ≤ a * ((batchCost U N:ℝ) / N) + b
  rw [← mul_div_assoc,div_le_iff₀ hn,add_mul,div_mul_cancel₀ _ hn.ne',mul_comm (b:ℝ)]
  exact_mod_cast h N

theorem Bound.trans (h : Bound S U a b) (g : Bound U W c e) :
    Bound S W (a*c) (a*e+b) := by
  intro N
  apply ((h N).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (g N)) _)).trans_eq
  ring

theorem Bound.mono (h : Bound S U a b) (hs : T ⊆ S) (ha : a ≤ c) (hb : b ≤ e) :
    Bound T U c e := fun N => ((batch_mono hs N).trans (h N)).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_left _ hb))

theorem after {y : ι → BooleanFunction n} {w : ι → ℕ} (h : ∀ i, Post S (y i) (w i)) :
    Bound (Set.range y) S 1 (∑ i, w i) := by
  unfold Post at h
  choose f hf hc using h
  have hi : Set.range y ⊆ (fun g => g ∘ ports S) '' Set.range f := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,Set.mem_range_self i,hf i⟩
  have ht : poolCost (Set.range f) ≤ ∑ i, w i :=
    (range_cost f).trans (sum_le_sum (fun i _ => (hc i).complexity_le))
  intro N
  rw [one_mul]
  exact ((batch_mono hi N).trans (batch_substitution _ _ _)).trans
    (Nat.add_le_add (batch_mono (ports_available S) N)
      ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ ht)))

theorem const_post (S : Pool n) (b : Bool) : Post S (fun _ => b) 1 :=
  ⟨fun _ => b,rfl,Synthesis.const b⟩

theorem grow {f : BooleanFunction n} (h : Post S f a) (he : a ≤ b) : Post S f b := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨g,hg,hc.mono Set.Subset.rfl Set.Subset.rfl he⟩

end Sparse

end QGCT.Gap.Tuple