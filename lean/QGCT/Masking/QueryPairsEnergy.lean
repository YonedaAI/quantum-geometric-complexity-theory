module

public import QGCT.Masking.QueryPairsSeparation

/-!
# Averaging tuple correlations over translation directions

For fixed switch pattern, all common translations act by a group.
The sum of the correlations is a positive multiple of a square norm.
The zero switch alone contributes the full number of directions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

variable {n k : ℕ} (A : Tuple n k → ℝ)

def pool (e : BitString k) (x : Tuple n k) := ∑ a, A (move a e x)

def corr (e : BitString k) := ∑ a : BitString n, ∑ x, A x * A (move a e x)

theorem pool_equiv (a : BitString n) (e : BitString k) (x : Tuple n k) :
    pool A e (move a e x) = pool A e x := by
  apply Fintype.sum_equiv (Rigidity.translate a)
  intro b
  rw [move_shift,Rigidity.translate_apply]

theorem corr_nonneg (e : BitString k) : 0 ≤ corr A e := by
  have he (a : BitString n) : ∑ x, A (move a e x) * pool A e x = corr A e := by
    rw [corr,sum_comm]
    simp_rw [← mul_sum]
    apply Fintype.sum_equiv ((move_twice a e).toPerm _)
    intro x
    exact congrArg (A (move a e x) * ·) (pool_equiv A a e x).symm
  have hh : ∑ x, pool A e x ^ 2 = Fintype.card (BitString n) * corr A e := by
    simp_rw [sq]
    conv_lhs =>
      enter [2,x,1]
      rw [pool]
    simp_rw [sum_mul]
    rw [sum_comm]
    simp_rw [he]
    simp
  exact nonneg_of_mul_nonneg_right (hh ▸ sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem corr_zero :
    corr A (origin k) = (2:ℝ)^n * ∑ x, A x^2 := by
  simp [corr,move_none,sq]

theorem corr_lower :
    (2:ℝ)^n * ∑ x, A x^2 ≤ ∑ e, corr A e := by
  rw [← corr_zero]
  exact single_le_sum (fun e _ => corr_nonneg A e) (mem_univ _)

theorem correlation_le (a : BitString n) (e : BitString k) :
    ∑ x, A x * A (move a e x) ≤ ∑ x, A x^2 := by
  have hh : ∑ x, A (move a e x)^2 = ∑ x, A x^2 :=
    Fintype.sum_equiv ((move_twice a e).toPerm _) _ _ (fun _ => rfl)
  have hu : ∑ x, 2*(A x * A (move a e x)) ≤ ∑ x, (A x^2 + A (move a e x)^2) :=
    sum_le_sum fun x _ => by nlinarith [sq_nonneg (A x - A (move a e x))]
  rw [← mul_sum,sum_add_distrib,hh] at hu
  linarith only [hu]

end Coherent.Pairs

end QGCT.Masking
