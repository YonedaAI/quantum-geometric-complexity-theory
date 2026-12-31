module

public import QGCT.Agreement.Partition

/-!
# Combining one common phase with a separate output for each cell
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

variable {e : I → BitString n}

def output (e : I → BitString n) (P : I → BitString k) (v : I → ℝ)
    (w : BitString n) (a : BooleanFunction k) :=
  ∑ i, v i * (chi (e i) w:ℝ) * sign (a (P i))

theorem align (e : I → BitString n) (P : I → BitString k) (v : I → ℝ)
    (w : BitString n) :
    ∃ a, output e P v w a = ∑ y, |reading e (cut P v y) w| := by
  let a (y : BitString k) := decide (reading e (cut P v y) w < 0)
  refine ⟨a,?_⟩
  unfold output
  rw [← sum_fiberwise univ P]
  refine sum_congr rfl fun y _ => ?_
  have hh (i) (hi : i ∈ univ.filter fun i => P i = y) :
      v i * (chi (e i) w:ℝ) * sign (a (P i)) =
        v i * (chi (e i) w:ℝ) * sign (a y) := by rw [(mem_filter.mp hi).2]
  have ht : (∑ i ∈ univ.filter (fun i => P i = y), v i * (chi (e i) w:ℝ)) =
      reading e (cut P v y) w := by
    simp [reading,cut,sum_filter,ite_mul]
  rw [sum_congr rfl hh,← sum_mul,ht]
  by_cases h : reading e (cut P v y) w < 0
  · simp [a,h,sign,abs_of_neg h]
  simp [a,h,sign,abs_of_nonneg (le_of_not_gt h)]

theorem insufficient (he : PairCode e) (P : I → BitString k) (v : I → ℝ)
    {B : ℝ} (hB : 0 < B) (hh : ∀ w a, B * output e P v w a < mass v) :
    B^2 * mass v < 3 * load P v := by
  let K := (Fintype.card (BitString n) : ℝ)
  have hK : 0 < K := mass_pos n
  have low : B * ∑ y, absolute e (cut P v y) < K * mass v := by
    unfold absolute
    rw [sum_comm,mul_sum]
    have hr : K * mass v = ∑ _ : BitString n, mass v := by simp [K]
    rw [hr]
    refine sum_lt_sum_of_nonempty univ_nonempty fun w _ => ?_
    obtain ⟨a,ha⟩ := align e P v w
    rw [← ha]
    exact hh w a
  have high : 3 * B^2 * K * mass v ≤ 3*K*load P v +
      2*B^3*∑ y, absolute e (cut P v y) := by
    rw [← total_weight P,mul_sum,load,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun y _ => cell he P v y hB.le
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [high,mul_lt_mul_of_pos_left low (sq_pos_of_pos hB)]

theorem list_bound {x : I → BitString d} (hx : Function.Injective x)
    (he : PairCode e) (v : I → ℝ) (hv : 0 < mass v) {B : ℝ} (hB : 0 < B)
    (hh : ∀ (W : Fin k → BitString d) w a,
      B * output e (Interpolation.project W ∘ x) v w a < mass v) :
    B^2 * (2:ℝ)^k < 3*((2:ℝ)^k-1+Fintype.card I) := by
  obtain ⟨W,hW⟩ := split_load x hx k v
  have hl := insufficient he _ v hB (hh W)
  apply lt_of_mul_lt_mul_right _ hv.le
  linarith only [hW,mul_lt_mul_of_pos_left hl (by positivity : (0:ℝ) < 2^k)]
end QGCT.Agreement
