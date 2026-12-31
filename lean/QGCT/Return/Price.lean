module

public import QGCT.Return.Residual
public import QGCT.TensorPricing.GraphOptimal

/-!
# An exact Euclidean price for arbitrary routing corrections
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
open scoped Fin.CommRing
variable {I K X α : Type*} [Fintype I] [DecidableEq I] [Field K]
    {L : ℕ} [NeZero L] {t : I → Fin L} {A : Matrix I I K}

open QGCT.TensorPricing
variable {E : Type*} [PseudoMetricSpace E] [Fintype X] [DecidableEq X]

def Costs (K : Type*) [Field K] (D : Network α X) (s z : X) (S : Set α) (x y : E) :=
  {p : ℝ | ∃ U : GL (Sites D z) K, Respects D s z S U ∧ p ∈ networkPrices x y (residual D z U)}

theorem physical_minimum (K : Type*) [Field K] (D : Network α X) (s z : X)
    (S : Set α) (x y : E) :
    IsLeast (Costs K D s z S x y)
      (if z ∈ reach S D {s} then 0 else dist x y * bits (lap D z)) := by
  have he := turn_minimum K D s z S
  constructor
  · obtain ⟨U,hu,hr⟩ := he.1
    refine ⟨U,hu,?_⟩
    have hb := (optimal_networkPrice x y (residual D z U)).1
    rw [twoSitePrice,hr] at hb
    split at hb <;> split <;> first | assumption | contradiction | simpa [bits] using hb
  rintro p ⟨U,hu,hp⟩
  apply le_trans _ ((optimal_networkPrice x y _).2 hp)
  have hl := he.2 (show (residual D z U).rank ∈ TurnRanks K D s z S from ⟨U,hu,rfl⟩)
  rw [twoSitePrice]
  split at hl
  · rw [ite_eq_left (by assumption)]
    exact mul_nonneg dist_nonneg (bits_nonneg _)
  rw [ite_eq_right (by assumption)]
  exact mul_le_mul_of_nonneg_left (bits_mono (Nat.succ_pos _) hl) dist_nonneg

omit [Fintype X] [DecidableEq X] in
theorem lap_length (D : Network α X) (z : X) :
    lap D z = 2*D.length + 2 := by rw [lap,bridge_length]

theorem free_iff (K : Type*) [Field K] (D : Network α X) (s z : X) (S : Set α)
    {x y : E} (hd : 0 < dist x y) : 0 ∈ Costs K D s z S x y ↔ z ∈ reach S D {s} := by
  have he := physical_minimum K D s z S x y
  by_cases hz : z ∈ reach S D {s}
  · rw [ite_eq_left hz] at he
    exact iff_of_true he.1 hz
  rw [ite_eq_right hz] at he
  have hl : 1 < lap D z := by rw [lap_length];omega
  exact iff_of_false (fun h => (mul_pos hd (bits_pos hl)).not_ge (he.2 h)) hz
end QGCT.Return
