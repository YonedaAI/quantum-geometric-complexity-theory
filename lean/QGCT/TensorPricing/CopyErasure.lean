module

public import QGCT.TensorPricing.CopyLabel

/-!
# Erasing a classical label

Erasing a label is the local linear map sending each of its basis vectors
to one. A redundant label can be removed after copying without affecting
the original matrix. In contrast, erasing the last copy of a single bit
can destroy arbitrarily much two-site price, with only zero-one entries
and no cancellation in the erasure sum.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

variable {K A H X Y E : Type*} [Field K] [PseudoMetricSpace E]

/-- Forget the marked left register by summing its coefficients. -/
def eraseLabel [Fintype A] (M : Matrix (A × X) Y K) : Matrix X Y K :=
  Matrix.of fun x y => ∑ i, M (i,x) y

theorem eraseLabel_rank_le [Fintype A] [Fintype X] [Finite Y] (M : Matrix (A × X) Y K) :
    (eraseLabel M).rank ≤ M.rank := by
  classical
  let L : Matrix X (A × X) K := Matrix.of fun x i => if x = i.2 then 1 else 0
  have he : eraseLabel M = L * M := by
    ext x y
    simp [eraseLabel, L, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]
  rw [he]
  exact Matrix.rank_mul_le_right _ _

theorem eraseLabel_price_le [Fintype A] [Fintype X] [Finite Y] (a b : E)
    (M : Matrix (A × X) Y K) : twoSitePrice a b (eraseLabel M) ≤ twoSitePrice a b M := by
  have he := price_sub_le_of_rank_le a b M (eraseLabel M) 1
    (by rw [Nat.one_mul]; exact eraseLabel_rank_le M)
  simpa only [bits_one, mul_zero, sub_nonpos] using he

/-- A copy can always be undone by erasing just the appended register. -/
@[simp] theorem erase_copyLabel [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    (h : A → H) (M : Matrix (A × X) Y K) :
    (eraseLabel (copyLabel h M)ᵀ)ᵀ = M := by
  ext ⟨i,x⟩ y
  simp [eraseLabel]

theorem copyLabel_rank_ge [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Finite X] [Fintype Y] (h : A → H) (M : Matrix (A × X) Y K) :
    M.rank ≤ (copyLabel h M).rank := by
  have he := eraseLabel_rank_le (copyLabel h M)ᵀ
  rw [← Matrix.rank_transpose (eraseLabel _), erase_copyLabel, Matrix.rank_transpose] at he
  exact he

theorem copyLabel_price_ge [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Finite X] [Fintype Y] (a b : E) (h : A → H) (M : Matrix (A × X) Y K) :
    twoSitePrice a b M ≤ twoSitePrice a b (copyLabel h M) := by
  have he := price_sub_le_of_rank_le a b (copyLabel h M) M 1
    (by rw [Nat.one_mul]; exact copyLabel_rank_ge h M)
  simpa only [bits_one, mul_zero, sub_nonpos] using he

/-- A single marked bit records whether two local basis indices agree. -/
def markedEquality (K X : Type*) [Field K] [DecidableEq X] : Matrix (Bool × X) X K :=
  Matrix.of fun i j => if i.1 = decide (i.2 = j) then 1 else 0

theorem markedEquality_boolean [DecidableEq X] (i : Bool × X) (j : X) :
    markedEquality K X i j = 0 ∨ markedEquality K X i j = 1 := by
  simp only [markedEquality, Matrix.of_apply]
  split <;> simp

@[simp] theorem rank_markedEquality [Fintype X] [DecidableEq X] :
    (markedEquality K X).rank = Fintype.card X := by
  refine le_antisymm (Matrix.rank_le_card_width _) ?_
  have he : (markedEquality K X).submatrix (fun i => (true,i)) id = 1 := by
    ext i j
    simp [markedEquality, Matrix.one_apply]
  have h := (markedEquality K X).rank_submatrix_le_of_finite_width (fun i => (true,i)) id
  rwa [he, Matrix.rank_one] at h

@[simp] theorem erase_markedEquality_apply [DecidableEq X] (i j : X) :
    eraseLabel (markedEquality K X) i j = 1 := by
  exact Fintype.sum_ite_eq' (decide (i = j)) (fun _ => (1 : K))

@[simp] theorem rank_erase_markedEquality [Fintype X] [DecidableEq X] [Nonempty X] :
    (eraseLabel (markedEquality K X)).rank = 1 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have he : eraseLabel (markedEquality K X) = vecMulVec (fun _ => 1) (fun _ => 1) := by
    ext i j
    simp [vecMulVec_apply]
  refine le_antisymm ?_ ?_
  · rw [he]
    exact Matrix.rank_vecMulVec_le _ _
  · have hm : (eraseLabel (markedEquality K X)).submatrix
        (fun _ : Unit => x) (fun _ : Unit => x) = 1 := by
      ext i j
      simp
    have h := (eraseLabel (markedEquality K X)).rank_submatrix_le_of_finite_width
      (fun _ : Unit => x) (fun _ : Unit => x)
    rwa [hm, Matrix.rank_one, Fintype.card_unit] at h

/-- The loss for a basis of `2 ^ n` labels is exactly `n` bits times distance. -/
theorem erase_loss_eq (K : Type*) [Field K] (a b : E) (n : ℕ) :
    twoSitePrice a b (markedEquality K (Fin (2 ^ n))) -
      twoSitePrice a b (eraseLabel (markedEquality K (Fin (2 ^ n)))) = dist a b * n := by
  have : Nonempty (Fin (2 ^ n)) := Fin.pos_iff_nonempty.mp (by positivity)
  simp [twoSitePrice]

/-- A single erased bit admits no uniform reverse price bound at positive
distance. The output still has positive rank. -/
theorem erase_loss_unbounded (K : Type*) [Field K] (a b : E) (hab : 0 < dist a b) (L : ℝ) :
    ∃ (n : ℕ) (M : Matrix (Bool × Fin n) (Fin n) K),
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧ (eraseLabel M).rank = 1 ∧
      L < twoSitePrice a b M - twoSitePrice a b (eraseLabel M) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (L / dist a b)
  have : Nonempty (Fin (2 ^ m)) := Fin.pos_iff_nonempty.mp (by positivity)
  refine ⟨2 ^ m, markedEquality K _, markedEquality_boolean, rank_erase_markedEquality, ?_⟩
  rw [erase_loss_eq, mul_comm]
  exact (div_lt_iff₀ hab).mp hm

end QGCT.TensorPricing
