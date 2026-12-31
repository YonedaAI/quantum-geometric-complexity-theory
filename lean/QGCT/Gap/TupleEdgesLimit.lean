module

public import QGCT.Gap.TupleEdgesApprox

/-!
# Exact leading constant in shared decoder complexity over the output count
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


namespace Edges

variable {g G : ℕ}

variable {P : Scheme g G} {u v : BitString (arity g d)} {i j : Fin G}


open Filter Topology

theorem root_large (k : ℕ) :
    (4:ℝ)^(k/6)*2^(k/6) ≤ Real.sqrt (2^k) := by
  apply (Real.le_sqrt (by positivity) (by positivity)).mpr
  have he : ((4:ℝ)^(k/6)*2^(k/6))^2 = 2^(6*(k/6)) := by
    rw [← mul_pow,← pow_mul,show (6:ℕ)*(k/6) = 3*(k/6*2) by omega,pow_mul 2]
    norm_num
  rw [he]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem rate (hk : 2 ≤ k) :
    |normalized k - Real.sqrt 2| ≤ 254 / (2:ℝ)^(k/6) := by
  have hp : 0 < Real.sqrt (2^k) := by positivity
  rw [normalized,div_sub' hp.ne',mul_comm (Real.sqrt (2^k)),abs_div,abs_of_pos hp]
  apply (div_le_div_iff₀ hp (by positivity)).mpr
  have hh := absolute hk
  rw [error,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hh
  apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^(k/6))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (root_large k) (by norm_num)

theorem limit : Tendsto normalized atTop (𝓝 (Real.sqrt 2)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (254/ε)
  refine ⟨6*m+2,fun k hk => ?_⟩
  rw [Real.dist_eq]
  apply (rate (by omega)).trans_lt
  rw [div_lt_iff₀ (by positivity),mul_comm ε,← div_lt_iff₀ hε]
  have hh : m < 2^(k/6) := lt_of_le_of_lt (by omega : m ≤ k/6) Nat.lt_two_pow_self
  exact hm.trans (by exact_mod_cast hh)

end Edges

end Cells

end QGCT.Gap.Tuple