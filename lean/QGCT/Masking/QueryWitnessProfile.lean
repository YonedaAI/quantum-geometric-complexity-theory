module

public import QGCT.Masking.QueryAnchorArithmetic
public import QGCT.Masking.QueryWitnessCanonical

/-!
# One measurement recovers every positive comparison at once

For a fixed reference class, the quantum test is independent of the
candidate. Its support and average rejection are exactly determined
by the class Gram matrix assembled from marked arithmetic data.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.TensorPricing
open scoped Classical

namespace Coherent.Witness

variable {P : Type*} [PseudoMetricSpace P] {a b : P} {n q : ℕ}
    {x : BooleanFunction n} {F : Finset (BooleanFunction n)}

def matrix (F : Finset (BooleanFunction n)) (q : ℕ) :=
  gram (t := q) (Recovery.distinct n (2*q)) F

theorem matrix_rank (F : Finset (BooleanFunction n)) (q : ℕ) :
    (matrix F q).rank = Module.finrank ℂ (space (cloud F) q) := gram_rank ..

theorem matrix_bound (hF : cloud F = F) (q : ℕ) : (matrix F q).rank ≤ #F := by
  rw [matrix_rank,hF]
  exact (finrank_range_le_card (R := ℂ) (fun f : F => column q f.val)).trans_eq
    (Fintype.card_coe F)

theorem blocked_full (h : ∀ x, ¬ Possible (cloud F) x q) :
    (matrix F q).rank = #(masks n q) := by
  obtain ⟨E,he⟩ := canonical (cloud F) q
  have hz (x) : E.accept x = 0 :=
    (le_of_not_gt fun hx => h x ((he.universal x).mp hx)).antisymm (E.effect _).1
  have hh := he.loss
  simp only [hz,sub_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  rw [matrix_rank]
  exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ (by positivity) hh.symm)

theorem universal (F : Finset (BooleanFunction n)) (q : ℕ) :
    ∃ E : Experiment n q,
      (∀ f, 0 < E.accept f ↔ (matrix F q).rank < (matrix (insert f F) q).rank) ∧
      (#(masks n q):ℝ) * (∑ f, (1-E.accept f)) =
        (matrix F q).rank * (Fintype.card (BooleanFunction n):ℝ) := by
  obtain ⟨E,he⟩ := canonical (cloud F) q
  exact ⟨E,fun f => (he.universal f).trans gram_criterion,by rw [matrix_rank]; exact he.loss⟩

theorem network_universal (hab : 0 < dist a b) (F : Finset (BooleanFunction n))
    (D : Data n q) (hd : D = Recovery.distinct n (2*q)) :
    ∃ E : Experiment n q,
      (∀ f, 0 < E.accept f ↔ Exposed a b D F f) ∧
      (#(masks n q):ℝ) * (∑ f, (1-E.accept f)) =
        (gram D F).rank * (Fintype.card (BooleanFunction n):ℝ) := by
  subst D
  obtain ⟨E,hE,h⟩ := universal F q
  exact ⟨E,fun f => (hE f).trans (exposed_iff hab _).symm,h⟩

theorem possible_iff_unsaturated :
    (∃ x, Possible (cloud F) x q) ↔ (matrix F q).rank < #(masks n q) := by
  constructor
  · rintro ⟨x,hx⟩
    exact (gram_criterion.mp hx).trans_le
      ((matrix (insert x F) q).rank_le_card_width.trans_eq (Fintype.card_coe _))
  intro h
  by_contra! hh
  exact h.ne (blocked_full hh)

end Coherent.Witness

end QGCT.Masking
