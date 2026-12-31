module

public import QGCT.Gap.RationalCover

/-!
# Exact price as a minimum over all real fractional covers

Rounding up the scaled coefficients incurs additive error bounded by
the number of pairs, independently of the scale. The converse bound
uses the rational cover recovered from an optimal execution.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {F : Family n} {w : Pair n → ℝ}

def pack (b : Pair n → ℕ) : Pairs n := ∑ D, b D • ({D} : Pairs n)

@[simp] theorem card_pack (b : Pair n → ℕ) : (pack b).card = ∑ D, b D := by
  simp [pack,Multiset.card_sum]

@[simp] theorem count_pack (b : Pair n → ℕ) (D : Pair n) : (pack b).count D = b D := by
  change Multiset.countAddMonoidHom D (∑ E, b E • ({E} : Pairs n)) = _
  rw [map_sum]
  change (∑ E, (b E • ({E} : Pairs n)).count D) = _
  simp [Multiset.count_nsmul,Multiset.count_singleton,mul_ite]

@[simp] theorem multiplicity_pack (b : Pair n → ℕ) (T : Triple n) :
    multiplicity T (pack b) = ∑ D ∈ eligible T, b D := by
  simp [← sum_count_eligible]

def rounding (w : Pair n → ℝ) (N : ℕ) : Pairs n := pack (fun D => ⌈(N : ℝ)*w D⌉₊)

theorem FractionalCover.round (hw : FractionalCover F w) (N : ℕ) :
    Covers F N (rounding w N) := by
  intro T ht
  rw [rounding,multiplicity_pack]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum]
  calc
    (N : ℝ) ≤ N * (∑ D ∈ eligible T, w D) := le_mul_of_one_le_right
      (Nat.cast_nonneg _) (hw.2 T ht)
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum fun _ _ => Nat.le_ceil _

theorem FractionalCover.round_size (hw : FractionalCover F w) (N : ℕ) :
    ((rounding w N).card : ℝ) ≤ N * (∑ D, w D) + Fintype.card (Pair n) := by
  have hu (D : Pair n) : (⌈(N : ℝ)*w D⌉₊ : ℝ) ≤ N * w D + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hw.1 D))).le
  simpa [rounding,Nat.cast_sum,sum_add_distrib,mul_sum] using
    sum_le_sum (s := univ) (fun D _ => hu D)

theorem FractionalCover.upper (hw : FractionalCover F w) :
    maximumPrice (outputs F) ≤ F.card + ∑ D, w D := by
  by_contra! h
  have hp := sub_pos.mpr h
  obtain ⟨N,hn⟩ := exists_nat_gt ((Fintype.card (Pair n) : ℝ) /
    (maximumPrice (outputs F) - (F.card + ∑ D, w D)))
  rw [div_lt_iff₀ hp] at hn
  linarith only [hn,(hw.round N).scaled_upper,hw.round_size N]

def fractionalCost (F : Family n) : ℝ :=
  sInf {r | ∃ w, FractionalCover F w ∧ (∑ D, w D) = r}

theorem fractional_least (F : Family n) :
    IsLeast {r | ∃ w, FractionalCover F w ∧ (∑ D, w D) = r}
      (maximumPrice (outputs F) - F.card) := by
  obtain ⟨N,hn,u,hu,he⟩ := rational_attained F
  constructor
  · exact ⟨_,hu.fractional hn,by rw [sum_weights,he,add_sub_cancel_left]⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact sub_le_iff_le_add'.mpr hw.upper

theorem fractional_exact (F : Family n) :
    maximumPrice (outputs F) = F.card + fractionalCost F := by
  rw [fractionalCost,(fractional_least F).csInf_eq,add_sub_cancel]

theorem fractional_attained (F : Family n) :
    ∃ N : ℕ, 0 < N ∧ ∃ u, Covers F N u ∧ FractionalCover F (weights u N) ∧
      (∑ D, weights u N D) = fractionalCost F := by
  obtain ⟨N,hn,u,hu,he⟩ := rational_attained F
  refine ⟨N,hn,u,hu,hu.fractional hn,?_⟩
  rw [sum_weights]
  exact add_left_cancel (he.symm.trans (fractional_exact F))

end QGCT.Gap.Cover
