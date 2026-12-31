module

public import QGCT.Comparison.Grid
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Strong decay and failure of norm decay

The negative square of the commutator is diagonal. Its powers erase
every fixed vector, even when their operator norms stay equal to one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

namespace QGCT.Comparison

open scoped Topology ENNReal InnerProductSpace

variable (s : Bool) (i : ℕ)

def K := probe s (detect (mask i))
def effect : Operator := -(K s i * K s i)
def eigen (w : Word) := frequency (level s i w.tail)
def sample (j : ℕ) := frequency (level s i (word j))

theorem idle : level s i [] = 0 := by
  have hp : score s [] = 0 := by
    have hd : depth [] = 0 := by rfl
    unfold score
    rw [hd]
    split <;> rfl
  exact Nat.eq_zero_of_le_zero ((level_le s i []).trans hp.le)

theorem indicator_square (x : Word) :
    (weight (strength s x) *
      ((detect (mask i)).value (swap ports x) - (detect (mask i)).value x))^2 = eigen s i x := by
  cases x
  · simp [eigen,idle]
  next b w =>
    rw [flip]
    simp only [eigen,level,frequency,strength,List.tail_cons,detect_value,mask,Set.mem_ofPred_eq]
    rcases Bool.eq_false_or_eq_true (bit i (false :: w)) with h₀|h₀ <;>
      rcases Bool.eq_false_or_eq_true (bit i (true :: w)) with h₁|h₁ <;>
      cases b <;> simp [h₀,h₁]

theorem effect_apply (v : Hilbert) (x : Word) :
    effect s i v x = (eigen s i x:ℂ) * v x := by
  change -(K s i (K s i v) x) = _
  unfold K
  rw [probe_apply,probe_apply,score_fixed,swap_twice,← indicator_square]
  push_cast
  ring

theorem iterate (n : ℕ) (v : Hilbert) (x : Word) :
    (effect s i ^ n) v x = (↑((eigen s i x)^n) : ℂ) * v x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change effect s i ((effect s i ^ n) v) x = _
    rw [effect_apply,ih,Complex.ofReal_mul,mul_assoc]

theorem eigen_nonneg (x : Word) : 0 ≤ eigen s i x := freq_nonneg _
theorem eigen_lt (x : Word) : eigen s i x < 1 := freq_lt _

theorem mass_power (n : ℕ) (v : Hilbert) :
    ‖(effect s i ^ n) v‖^2 = ∑' x, (eigen s i x^n * ‖v x‖)^2 := by
  have hp : 0 < (2:ℝ≥0∞).toReal := by norm_num
  simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat,iterate,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (eigen_nonneg _ _ _) _)]
    using lp.norm_rpow_eq_tsum hp ((effect s i ^ n) v)

theorem strong (v : Hilbert) :
    Tendsto (fun n : ℕ => (effect s i ^ n) v) atTop (𝓝 0) := by
  have hd : Summable (fun x => ‖v x‖^2) := by
    simpa using (lp.memℓp v).summable (show 0 < (2:ℝ≥0∞).toReal by norm_num)
  have ht := tendsto_tsum_of_dominated_convergence
    (f := fun n x => (eigen s i x^n * ‖v x‖)^2) (g := fun _ => 0) hd
    (fun x => by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (eigen_nonneg s i x) (eigen_lt s i x)
      simpa using (h.mul_const ‖v x‖).pow 2)
    (Eventually.of_forall (fun n x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hx := eigen_nonneg s i x
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ hx (eigen_lt s i x).le)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [← mass_power,tsum_zero] at ht
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht.sqrt

end QGCT.Comparison
