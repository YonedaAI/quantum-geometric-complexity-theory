module

public import QGCT.Gap.ExactCover

/-!
# A common denominator attaining the exact submodular price

The reserve in the optimal batch certificate cancels from every
marginal count. The resulting cover can be executed without a reserve.
Consequently some finite batch attains the asymptotic price exactly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n N : ℕ} {F : Family n} {u : Pairs n}

theorem Covers.scaled_upper (hu : Covers F N u) :
    (N : ℝ) * maximumPrice (outputs F) ≤ N * (F.card : ℝ) + u.card := by
  apply ((bounded_overhead (outputs F)).choose_spec N).1.trans
  exact_mod_cast hu.upper

theorem Covers.normalized_upper (hu : Covers F N u) (hn : 0 < N) :
    maximumPrice (outputs F) ≤ F.card + (u.card : ℝ) / N := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [hu.scaled_upper]

theorem rational_attained (F : Family n) :
    ∃ N : ℕ, 0 < N ∧ ∃ u, Covers F N u ∧
      maximumPrice (outputs F) = F.card + (u.card : ℝ) / N := by
  obtain ⟨b,hb,p,hp,Z,N,c,hn,hr,hc⟩ := exact_certificate (outputs F)
  obtain ⟨u,hu,hd⟩ := reserve_lower hr
  have he : (N : ℝ) * maximumPrice (outputs F) = c := by
    rw [← hp,← mul_div_assoc,div_eq_iff (show (b : ℝ) ≠ 0 from (Nat.cast_pos.mpr hb).ne')]
    exact_mod_cast hc
  refine ⟨N,hn,u,hu,le_antisymm (hu.normalized_upper hn) ?_⟩
  rw [← le_sub_iff_add_le',div_le_iff₀ (Nat.cast_pos.mpr hn)]
  have hl : (N : ℝ) * F.card + u.card ≤ c := by exact_mod_cast hd
  linarith only [he,hl]

/-- No reserve is needed to attain the optimum on this class. -/
theorem exact_batch (F : Family n) :
    ∃ N : ℕ, 0 < N ∧ (batchCost (outputs F) N : ℝ) = N * maximumPrice (outputs F) := by
  obtain ⟨N,hn,u,hu,he⟩ := rational_attained F
  refine ⟨N,hn,le_antisymm ?_ (((bounded_overhead (outputs F)).choose_spec N).1)⟩
  rw [he,mul_add,mul_div_cancel₀ _ ((Nat.cast_pos.mpr hn : (0 : ℝ) < _).ne')]
  exact_mod_cast hu.upper

def eligible (T : Triple n) : Finset (Pair n) := univ.filter (Hit T)

@[simp] theorem mem_eligible {D : Pair n} {T : Triple n} : D ∈ eligible T ↔ Hit T D := by
  simp [eligible]

def FractionalCover (F : Family n) (w : Pair n → ℝ) : Prop :=
  (∀ D, 0 ≤ w D) ∧ ∀ T ∈ F, 1 ≤ ∑ D ∈ eligible T, w D

def weights (u : Pairs n) (N : ℕ) (D : Pair n) : ℝ := (u.count D : ℝ) / N

theorem sum_count (u : Pairs n) : ∑ D : Pair n, u.count D = u.card :=
  Multiset.sum_count_eq_card (fun _ _ => mem_univ _)

theorem sum_count_eligible (u : Pairs n) (T : Triple n) :
    ∑ D ∈ eligible T, u.count D = multiplicity T u := by
  rw [eligible,sum_filter,multiplicity,Multiset.countP_eq_card_filter]
  simpa only [Multiset.count_filter] using sum_count (u.filter (Hit T))

theorem sum_weights (u : Pairs n) (N : ℕ) :
    ∑ D, weights u N D = (u.card : ℝ) / N := by
  rw [← sum_count,Nat.cast_sum,sum_div]
  rfl

theorem sum_eligible_weights (u : Pairs n) (N : ℕ) (T : Triple n) :
    ∑ D ∈ eligible T, weights u N D = (multiplicity T u : ℝ) / N := by
  rw [← sum_count_eligible,Nat.cast_sum,sum_div]
  rfl

theorem Covers.fractional (hu : Covers F N u) (hn : 0 < N) :
    FractionalCover F (weights u N) := by
  refine ⟨fun D => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),fun T ht => ?_⟩
  rw [sum_eligible_weights,le_div_iff₀ (Nat.cast_pos.mpr hn),one_mul]
  exact_mod_cast hu T ht

end QGCT.Gap.Cover
