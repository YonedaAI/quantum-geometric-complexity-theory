module

public import QGCT.Chain.Minimax
public import QGCT.Prefix.Soft

/-!
# Exact obstruction to a common test on the column coordinate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Matrix TensorPricing Chain

theorem grid_nested : Nested (grid D c m ℝ) where
  bits := binary D c m
  ordered := by
    intro a b hab j
    rw [entry,entry]
    split
    · next h => rw [ite_eq_left (h.trans hab)]
    split <;> norm_num

theorem column_law {ε : ℝ} (e : 0 ≤ ε) {k : ℕ} (hk : 0 < k) :
    Demands (grid D c m ℝ) ε k ↔ k ≤ (seen D c m).card ∧ (2*(k:ℝ)-1)*ε < 1 := by
  rw [minimax (grid_nested D c m) e hk,grid_rank]

theorem bounded_price {E : Type*} [PseudoMetricSpace E] (x y : E)
    {ε : ℝ} (e : 0 ≤ ε) {k : ℕ} (hk : 0 < k)
    (hd : 1 ≤ (2*(k:ℝ)-1)*ε) {w : Fin (m+1) → ℝ}
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) :
    ∃ A, Close w ε (grid D c m ℝ) A ∧ A.rank < k ∧
      ∃ r ∈ networkPrices x y A, r ≤ dist x y * bits k := by
  obtain ⟨A,ha,hr⟩ := Chain.bounded (grid_nested D c m) e hk hd hw ht
  refine ⟨A,ha,hr,_,(optimal_networkPrice x y A).1,?_⟩
  rw [twoSitePrice]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  rcases Nat.eq_zero_or_pos A.rank with h|h
  · rw [h,show bits 0 = 0 by simp [bits]]
    exact bits_nonneg _
  exact bits_mono h hr.le
end QGCT.Prefix
