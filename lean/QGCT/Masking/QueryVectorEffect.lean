module

public import QGCT.Masking.QueryVectorCharacter

/-!
# Coherent comparison with arbitrary nonlinear sitewise preprocessing
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable (R : Reader (BitString m) n j c)

def Reader.total (F : BitString n → BitString j) (u : BooleanFunction m → ℂ) := ∑ a, u (R.row F a)

theorem budget_bound (F G : BitString n → BitString j) {u : BooleanFunction m → ℂ}
    (h : Cycles.Budget d v u) :
    ‖R.total F u - R.total G u‖ ≤ v * (2*c*(d:ℝ)*edits F G/2^n * (2^n)^c) := by
  induction h with
  | term hm xs z =>
    have hh (V : BitString n → BitString j) :
        R.total V (fun f => z * ∏ i, (sign (f (xs i)):ℂ)) =
          z * (R.observed V (character xs):ℂ) := by
      simp only [Reader.total,Reader.observed,character,Complex.ofReal_sum,Complex.ofReal_prod,mul_sum]
    rw [hh,hh,← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (char_uniform R F G hm xs) (norm_nonneg _)
  | @add a b u v _ _ ih ih' =>
    have hh (V : BitString n → BitString j) : R.total V (fun f => u f+v f) =
        R.total V u + R.total V v := sum_add_distrib
    rw [hh,hh,add_sub_add_comm,add_mul]
    exact (norm_add_le ..).trans (add_le_add ih ih')
  | weaken _ hl ih => exact ih.trans (mul_le_mul_of_nonneg_right hl (by positivity))

theorem effect_bound (F G : BitString n → BitString j)
    {E : Experiment m t} (h : Cycles.AcceptanceBudget E v) :
    |R.observed F E.accept - R.observed G E.accept| / (2^n)^c ≤ 4*c*t*v*edits F G/2^n := by
  have hh := budget_bound R F G h
  simp only [Reader.total,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hh
  rw [div_le_iff₀ (by positivity)]
  apply hh.trans_eq
  push_cast
  ring

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
