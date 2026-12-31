module

public import QGCT.TensorPricing.Bond
public import Mathlib.Data.Fintype.Prod

/-!
# Exact contextual two-site rank and price

A two-site linear transformation has coefficients indexed by the local
output and input at each site. Grouping both indices at the same site gives
a matrix `T`. In any auxiliary context, applying the transformation multiplies
the input rank by at most `rank T`. Two local reference copies attain the
bound from an input of rank one. Consequently the same witness realizes
the largest possible increase of the two-site logarithmic price.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

universe u v

variable {K : Type*} [Field K] {A : Type u} {B : Type v} {C D X Y : Type*}
    [Fintype A] [Fintype B]

/-- Apply the two-site transformation to the marked registers `A, B`,
leaving arbitrary finite local auxiliary registers `X, Y` unchanged. -/
def applyProcess (T : Matrix (C × A) (D × B) K) (M : Matrix (A × X) (B × Y) K) :
    Matrix (C × X) (D × Y) K :=
  Matrix.of fun i j => ∑ z : A × B, T (i.1, z.1) (j.1, z.2) * M (z.1, i.2) (z.2, j.2)

private theorem mul_as_sum_prod {I J : Type*} [Fintype I] [Fintype J]
    (a : I → K) (b : J → K) :
    (∑ i, a i) * (∑ j, b j) = ∑ z : I × J, a z.1 * b z.2 := by
  rw [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]

/-- The product of a process bond and a context bond is sufficient. -/
theorem process_factorization {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix (C × A) I K) (V : Matrix I (D × B) K)
    (W : Matrix (A × X) J K) (Z : Matrix J (B × Y) K) :
    ∃ (L : Matrix (C × X) (I × J) K) (R : Matrix (I × J) (D × Y) K),
      applyProcess (U * V) (W * Z) = L * R := by
  let L : Matrix (C × X) (I × J) K :=
    Matrix.of fun i k => ∑ a, U (i.1, a) k.1 * W (a, i.2) k.2
  let R : Matrix (I × J) (D × Y) K :=
    Matrix.of fun k j => ∑ b, V k.1 (j.1, b) * Z k.2 (b, j.2)
  refine ⟨L, R, ?_⟩
  ext i j
  simp only [applyProcess, Matrix.of_apply, Matrix.mul_apply, L, R, mul_as_sum_prod]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  ac_rfl

variable [Fintype C] [Fintype D]

theorem rank_applyProcess_le [Fintype X] [Fintype Y] (T : Matrix (C × A) (D × B) K)
    (M : Matrix (A × X) (B × Y) K) :
    (applyProcess T M).rank ≤ T.rank * M.rank := by
  obtain ⟨U, V, hT⟩ := carries_rank T
  obtain ⟨W, Z, hM⟩ := carries_rank M
  obtain ⟨L, R, he⟩ := process_factorization U V W Z
  rw [← hT, ← hM] at he
  rw [he]
  simpa using rank_le_shared_index L R

/-- Local equality tests on both sides, with no shared information between sites. -/
def localReference (K A B : Type*) [Field K] [DecidableEq A] [DecidableEq B] :
    Matrix (A × A) (B × B) K :=
  vecMulVec (fun i => if i.1 = i.2 then 1 else 0) (fun j => if j.1 = j.2 then 1 else 0)

omit [Fintype C] [Fintype D] in
@[simp] theorem applyProcess_reference [DecidableEq A] [DecidableEq B]
    (T : Matrix (C × A) (D × B) K) :
    applyProcess T (localReference K A B) = T := by
  ext ⟨c, a⟩ ⟨d, b⟩
  simp [applyProcess, localReference, vecMulVec_apply, Fintype.sum_prod_type, mul_ite]

omit [Fintype A] in
theorem rank_localReference [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B] :
    (localReference K A B).rank = 1 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  refine le_antisymm ?_ ?_
  · exact Matrix.rank_vecMulVec_le _ _
  have he : (localReference K A B).submatrix (fun _ : Unit => (a,a)) (fun _ : Unit => (b,b)) =
      (1 : Matrix Unit Unit K) := by
    ext i j
    simp [localReference, vecMulVec_apply]
  have hle := (localReference K A B).rank_submatrix_le_of_finite_width
    (fun _ : Unit => (a,a)) (fun _ : Unit => (b,b))
  simpa only [he, Matrix.rank_one, Fintype.card_unit] using hle

/-- A proposed rank multiplier works in all auxiliary contexts. The context
types in this predicate share the universes of the input types. The direct
upper bound `rank_applyProcess_le` has no such restriction. -/
def RankMultiplier (T : Matrix (C × A) (D × B) K) (d : ℕ) : Prop :=
  ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (M : Matrix (A × X) (B × Y) K),
    (applyProcess T M).rank ≤ d * M.rank

/-- The optimal multiplicative constant equals the reshaped operator rank. -/
theorem rankMultiplier_iff [Nonempty A] [Nonempty B] (T : Matrix (C × A) (D × B) K)
    (d : ℕ) : RankMultiplier T d ↔ T.rank ≤ d := by
  classical
  constructor
  · intro h
    simpa only [applyProcess_reference, rank_localReference, Nat.mul_one]
      using h A B (localReference K A B)
  · intro h X Y _ _ M
    exact (rank_applyProcess_le T M).trans (Nat.mul_le_mul_right _ h)

variable {E : Type*} [PseudoMetricSpace E]

/-- A purely rank-based price inequality. The case of zero output uses the
project convention `bits 0 = 0`, and is handled separately. -/
theorem price_sub_le_of_rank_le {U V U' V' : Type*} (a b : E)
    (M : Matrix U V K) (N : Matrix U' V' K) (d : ℕ) (h : N.rank ≤ d * M.rank) :
    twoSitePrice a b N - twoSitePrice a b M ≤ dist a b * bits d := by
  rw [twoSitePrice, twoSitePrice, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  by_cases hn : N.rank = 0
  · have hzero : bits 0 = 0 := by simp [bits]
    rw [hn, hzero]
    exact (sub_nonpos.mpr (bits_nonneg _)).trans (bits_nonneg d)
  have hp := Nat.pos_of_ne_zero hn
  have hprod := Nat.lt_of_lt_of_le hp h
  have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod.ne')
  have hm : 0 < M.rank := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod.ne')
  exact sub_le_iff_le_add.mpr ((bits_mono hp h).trans_eq (bits_mul hd hm))

theorem price_applyProcess_le [Fintype X] [Fintype Y] (a b : E)
    (T : Matrix (C × A) (D × B) K) (M : Matrix (A × X) (B × Y) K) :
    twoSitePrice a b (applyProcess T M) - twoSitePrice a b M ≤ twoSitePrice a b T :=
  price_sub_le_of_rank_le a b _ _ _ (rank_applyProcess_le T M)

/-- Attainable price increments, over all nonzero-rank finite contexts. -/
def contextGains (a b : E) (T : Matrix (C × A) (D × B) K) : Set ℝ :=
  {p | ∃ (X : Type u) (Y : Type v) (_ : Fintype X) (_ : Fintype Y)
      (M : Matrix (A × X) (B × Y) K), 0 < M.rank ∧
        p = twoSitePrice a b (applyProcess T M) - twoSitePrice a b M}

/-- The bound is attained, including when the sites coincide. -/
theorem greatest_context_gain [Nonempty A] [Nonempty B] (a b : E)
    (T : Matrix (C × A) (D × B) K) :
    IsGreatest (contextGains a b T) (twoSitePrice a b T) := by
  classical
  constructor
  · refine ⟨A, B, inferInstance, inferInstance, localReference K A B, ?_, ?_⟩
    · rw [rank_localReference]
      exact Nat.one_pos
    · simp [twoSitePrice, rank_localReference]
  · rintro _ ⟨X, Y, hX, hY, M, _, rfl⟩
    exact price_applyProcess_le a b T M

end QGCT.TensorPricing
