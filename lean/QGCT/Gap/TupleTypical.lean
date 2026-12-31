module

public import QGCT.Gap.TupleUpper
public import QGCT.Gap.TupleCount
public import QGCT.Gap.TuplePost

/-!
# One exceptional set for every split of the variables

A Shannon-hard scalar table controls the cost of every tuple at
the same total width. One event suffices for all choices of
address wires, data wires and arrangements of the truth table.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open Filter Topology

variable {c : ℕ} {f : BooleanFunction m}

abbrev gates (f : BooleanFunction m) := complexity interpretation (single f)

structure Typical (c : ℕ) (f : BooleanFunction m) : Prop where
  hard : 2^m < m*gates f
  dominates (n d : ℕ) : n+d = m → ∀ v : Table n d,
    c*max n d*poolCost (Set.range v) ≤ (c+1)*m*gates f

def exceptional (c m : ℕ) : Set (BooleanFunction m) := {f | ¬ Typical c f}

theorem eventually_covered (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, exceptional c m ⊆ Boolean.computableFunctions m (2^m / m) := by
  obtain ⟨m₀,h⟩ := upper hc
  filter_upwards [eventually_ge_atTop (m₀+1)] with m hm
  intro f hf
  apply small_iff.mpr
  by_contra hn
  have hh : 2^m < m*gates f := lt_of_not_ge (fun he =>
    hn ((Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm]; exact he)))
  apply hf
  refine ⟨hh,fun n d he v => (h n d (by omega) v).trans ?_⟩
  rw [he,mul_assoc]
  exact Nat.mul_le_mul_left _ hh.le

theorem density (hc : 0 < c) :
    Tendsto (fun m : ℕ => ((exceptional c m).ncard : ℝ) / 2^(2^m : ℕ)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun m => by positivity) _
    Boolean.Shannon.tendsto_card_computableFunctions_div
  filter_upwards [eventually_covered hc] with m hm
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_mono hm)) (by positivity)

theorem exception_count (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 8 ≤ L → 2^L ≤ m →
      (exceptional c m).ncard ≤ 2^(2^m - (L-8)*(2^m/m)) := by
  filter_upwards [eventually_covered hc,Nat.eventually_add_one_le_pow_div
    (show 1 < 2 by decide)] with m h h'
  intro L hL hp
  have h₁ : L ≤ m := (Nat.lt_two_pow_self (n:=L)).le.trans hp
  have h₂ : 2^m/m ≤ 2^(m-L) := by
    apply Nat.div_le_of_le_mul
    exact (show 2^m = 2^L * 2^(m-L) by rw [← pow_add,Nat.add_sub_of_le h₁]).trans_le
      (Nat.mul_le_mul_right _ hp)
  apply ((Set.ncard_mono h).trans (count h' h₂)).trans
  apply Nat.pow_le_pow_right (by decide)
  have hu : (m-L+8)*(2^m/m) + (L-8)*(2^m/m) ≤ 2^m := by
    rw [← add_mul,show m-L+8+(L-8) = m by omega]
    exact Nat.mul_div_le _ _
  omega

theorem Typical.pos (h : Typical c f) : 0 < m := by
  cases m with
  | zero => have := h.hard; simp at this
  | succ m => omega

theorem Typical.twice (h : Typical c f) (he : n+d = m) (v : Table n d) :
    c*poolCost (Set.range v) ≤ 2*(c+1)*gates f := by
  have hu := h.dominates _ _ he v
  have hm : m ≤ 2*max n d := by omega
  have hp : 0 < max n d := by have := h.pos; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  have hv := hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  linarith only [hv]

end QGCT.Gap.Tuple
