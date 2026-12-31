module

public import QGCT.LinearRank.Stability
public import QGCT.Submodular.Gates

/-!
# Integer submodular prices and real rank

Here the real rank retains the original integer units. All inequalities
refer to the unrounded price, so converting back to natural numbers loses
no slack. The gate allowance is the common denominator of the price.
-/

@[expose] public section

noncomputable section

namespace QGCT.SubmodPrice

open Cslib Cslib.Circuits QGCT.LinearRank

variable {n b : ℕ} (p : SubmodPrice n b)

def realRank : Rank (BooleanFunction n) where
  value S := p.value S
  empty := by
    have h : p.value ∅ = 0 := Nat.eq_zero_of_le_zero ((p.mono (Set.empty_subset _)).trans p.free.le)
    rw [h, Nat.cast_zero]
  mono _ _ h := Nat.cast_le.mpr (p.mono h)
  square S T := by exact_mod_cast p.submod S T

@[simp] theorem realRank_value (S : Pool n) : p.realRank.value S = p.value S := rfl

theorem realRank_free : p.realRank.value (inputs n) = 0 := by
  rw [realRank_value, p.free, Nat.cast_zero]

theorem realRank_gates : GateBound p.realRank b := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  intro S o v hv
  change (p.value (insert (applyGate o v) S) : ℝ) ≤ p.value S + (b : ℝ)
  exact_mod_cast p.step S o v hv

theorem ingleton_bound (h : p.realRank.Ingleton) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * n + 6) * b := by
  have he := h.linear_bound p.realRank_gates p.realRank_free f
  rw [realRank_value] at he
  exact_mod_cast he

theorem local_ingleton_bound {t : ℕ} (h : p.realRank.LocalIngleton t) (f : BooleanFunction n) :
    p.value {f} ≤ (39258180 * n + 6) * b + 978120 * n * t := by
  have he := h.linear_bound p.realRank_gates p.realRank_free f
  rw [realRank_value] at he
  exact_mod_cast he

/-- A quantitative violation written with two sums of five integer ranks.
The positive part is taken only after each side has been added exactly. -/
def excess (A B C D : Pool n) : ℕ :=
  p.value A + p.value B + p.value (C ∪ D) +
    p.value ((A ∪ B) ∪ C) + p.value ((A ∪ B) ∪ D) -
  (p.value (A ∪ B) + p.value (A ∪ C) + p.value (A ∪ D) + p.value (B ∪ C) + p.value (B ∪ D))

theorem gap_le_excess (A B C D : Pool n) :
    p.realRank.gap A B C D ≤ p.excess A B C D := by
  rw [Rank.gap_eq, sub_le_iff_le_add]
  simp only [realRank_value]
  norm_cast
  unfold excess
  omega

theorem excess_pos_iff (A B C D : Pool n) :
    0 < p.excess A B C D ↔ 0 < p.realRank.gap A B C D := by
  rw [Rank.gap_eq, sub_pos, excess]
  simp only [realRank_value]
  norm_cast
  omega

/-- A common pair and background suffice for the whole truth-table space. -/
theorem extremal_gap :
    ∃ (Z : Pool n) (X Y : BooleanFunction n),
      let ξ := p.realRank.gap (insert (meet X Y) Z) (insert (join X Y) Z) (insert X Z) (insert Y Z)
      p.realRank.LocalIngleton ξ ∧
        ∀ f, (p.value {f} : ℝ) ≤ (39258180 * (n : ℝ) + 6) * b + 978120 * n * ξ :=
  Rank.exists_extremal_gap p.realRank_gates p.realRank_free

end QGCT.SubmodPrice
