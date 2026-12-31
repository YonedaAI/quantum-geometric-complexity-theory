module

public import QGCT.Quantum.Verifier
public import CslibFrontier.Foundations.Quantum.SymSubspace
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Copy-only discrimination of verifier states

The test acts on CSLib's full tensor power, whose basis is the type of tuples.
Only the copies carry information about which alternative was selected. No
bound on algorithms receiving the predicate or its preparation unitary follows.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (tensorPowerState tensorPowerState_apply norm_tensorPowerState)
open Finset

namespace QGCT.Quantum

section Tensor

variable {ι : Type*} [Fintype ι]

/-- Multiplicativity proved from the tuple amplitudes, also for zero copies. -/
theorem inner_tensorPowerState (k : ℕ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ (tensorPowerState k x) (tensorPowerState k y) = (inner ℂ x y) ^ k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fintype.sum_pow]
  simp only [Pi.star_apply, tensorPowerState_apply, star_prod, prod_mul_distrib]

/-- Given overlap `1 - d`, the squared bias of *any* binary test is at most
`1 - (1 - d)^(2k)` for `k` coherent copies. -/
theorem copy_bias_bound (k : ℕ) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (d : ℝ) (hxy : inner ℂ x y = ((1 - d : ℝ) : ℂ))
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → ι))) (hA : IsEffect A) :
    (prob A (tensorPowerState k x) - prob A (tensorPowerState k y)) ^ 2 ≤
      1 - (1 - d) ^ (2 * k) := by
  have h := bias_sq_le A hA (tensorPowerState k x) (tensorPowerState k y)
    (by rw [norm_tensorPowerState, hx, one_pow])
    (by rw [norm_tensorPowerState, hy, one_pow])
  rw [inner_tensorPowerState, hxy, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul] at h
  exact h

/-- Necessary condition for both conditional errors to be at most `ε ≤ 1/2`. -/
theorem copy_error_constraint (k : ℕ) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (d : ℝ) (hxy : inner ℂ x y = ((1 - d : ℝ) : ℂ))
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → ι))) (hA : IsEffect A)
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (h₁ : 1 - ε ≤ prob A (tensorPowerState k x))
    (h₂ : prob A (tensorPowerState k y) ≤ ε) :
    (1 - d) ^ (2 * k) ≤ 4 * ε * (1 - ε) := by
  have hb := copy_bias_bound k x y hx hy d hxy A hA
  have hl : (1 - 2 * ε) ^ 2 ≤
      (prob A (tensorPowerState k x) - prob A (tensorPowerState k y)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith only [hb, hl]

/-- The exact logarithmic necessary bound away from the degenerate endpoints. -/
theorem copy_lower_bound_log (k : ℕ) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (d : ℝ) (hxy : inner ℂ x y = ((1 - d : ℝ) : ℂ))
    (hd₀ : 0 < d) (hd₁ : d < 1)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → ι))) (hA : IsEffect A)
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (h₁ : 1 - ε ≤ prob A (tensorPowerState k x))
    (h₂ : prob A (tensorPowerState k y) ≤ ε) :
    Real.log (1 / (4 * ε * (1 - ε))) / (-2 * Real.log (1 - d)) ≤ k := by
  have h := copy_error_constraint k x y hx hy d hxy A hA ε hε h₁ h₂
  have hpos : 0 < 1 - d := sub_pos.mpr hd₁
  have hn := Real.log_neg hpos (sub_lt_self _ hd₀)
  have hlog := Real.log_le_log (pow_pos hpos _) h
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  rw [one_div, Real.log_inv, div_le_iff₀ (by linarith : 0 < -2 * Real.log (1 - d))]
  linarith only [hlog]

/-- A convenient polynomial necessary bound via Bernoulli's inequality. -/
theorem copy_lower_bound_linear (k : ℕ) (x y : EuclideanSpace ℂ ι)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (d : ℝ) (hxy : inner ℂ x y = ((1 - d : ℝ) : ℂ))
    (hd : d ≤ 1)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → ι))) (hA : IsEffect A)
    (ε : ℝ) (hε : ε ≤ 1 / 2)
    (h₁ : 1 - ε ≤ prob A (tensorPowerState k x))
    (h₂ : prob A (tensorPowerState k y) ≤ ε) :
    (1 - 2 * ε) ^ 2 ≤ 2 * k * d := by
  have h := copy_error_constraint k x y hx hy d hxy A hA ε hε h₁ h₂
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ -d) (2 * k)
  rw [← sub_eq_add_neg, Nat.cast_mul, Nat.cast_ofNat] at hb
  linarith only [h, hb]

end Tensor

variable {W : Type*} [Fintype W]

/-- Disagreement mass of two verifiers under a common witness distribution. -/
def disagreement (μ : W → ℝ) (f g : W → Bool) : ℝ :=
  ∑ w, if f w = g w then 0 else μ w

theorem inner_eq_one_sub_disagreement (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hsum : ∑ w, μ w = 1) (f g : W → Bool) :
    inner ℂ (weightedState μ f) (weightedState μ g) =
      ((1 - disagreement μ f g : ℝ) : ℂ) := by
  rw [inner_weightedState _ hμ]
  apply congrArg Complex.ofReal
  rw [eq_sub_iff_add_eq, disagreement, ← sum_add_distrib, ← hsum]
  refine sum_congr rfl fun w _ => ?_
  split <;> simp

theorem weighted_copy_bias_bound (k : ℕ) (μ : W → ℝ) (hμ : ∀ w, 0 ≤ μ w)
    (hsum : ∑ w, μ w = 1) (f g : W → Bool)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → W × Bool))) (hA : IsEffect A) :
    (prob A (tensorPowerState k (weightedState μ f)) -
      prob A (tensorPowerState k (weightedState μ g))) ^ 2 ≤
        1 - (1 - disagreement μ f g) ^ (2 * k) :=
  copy_bias_bound k _ _ (weightedState_unit μ hμ hsum f) (weightedState_unit μ hμ hsum g)
    _ (inner_eq_one_sub_disagreement μ hμ hsum f g) A hA

/-- Copies of the uniform verifier, in the full joint space. -/
def copies (k : ℕ) (f : W → Bool) : EuclideanSpace ℂ (Fin k → W × Bool) :=
  tensorPowerState k (verifierState f)

theorem copies_unit [Nonempty W] (k : ℕ) (f : W → Bool) : ‖copies k f‖ = 1 := by
  rw [copies, norm_tensorPowerState, verifierState_unit, one_pow]

theorem inner_reject_verifier [Nonempty W] (f : W → Bool) :
    inner ℂ (verifierState (fun _ => false)) (verifierState f) =
      ((1 - ((accepting f).card : ℝ) / Fintype.card W : ℝ) : ℂ) := by
  have hn : (Fintype.card W : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold verifierState
  rw [inner_eq_one_sub_disagreement _ (fun _ => by positivity) (by simp [hn])]
  congr 2
  rw [disagreement, accepting, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun w _ => ?_
  cases f w <;> simp

theorem inner_reject_copies [Nonempty W] (k : ℕ) (f : W → Bool) :
    inner ℂ (copies k (fun _ => false)) (copies k f) =
      (((1 - ((accepting f).card : ℝ) / Fintype.card W) ^ k : ℝ) : ℂ) := by
  rw [copies, copies, inner_tensorPowerState, inner_reject_verifier, Complex.ofReal_pow]

/-- At error `1/3`, the product of copies and accepting witnesses is at least
one eighteenth of the witness universe size. The designated effect declares zero. -/
theorem copy_count_lower_bound [Nonempty W] (k : ℕ) (f : W → Bool)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → W × Bool))) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (copies k (fun _ => false)))
    (hf : prob A (copies k f) ≤ 1 / 3) :
    Fintype.card W ≤ 18 * k * (accepting f).card := by
  have hn : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hd : ((accepting f).card : ℝ) / Fintype.card W ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast card_le_univ _
  have h := copy_lower_bound_linear k _ _ (verifierState_unit (fun _ => false))
    (verifierState_unit f) _ (inner_reject_verifier f) hd A hA (1 / 3) (by norm_num)
    (by rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; exact h₀) hf
  rw [← mul_div_assoc (2 * (k : ℝ)), le_div_iff₀ hn] at h
  have : (Fintype.card W : ℝ) ≤ 18 * k * (accepting f).card := by linarith only [h]
  exact_mod_cast this

/-- Zero versus exactly one accepting witness requires `k ≥ |W|/18`, even
when the test knows both candidate predicates. -/
theorem unique_copy_lower_bound [Nonempty W] (k : ℕ) (f : W → Bool)
    (hunique : ∃! w, f w = true)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → W × Bool))) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (copies k (fun _ => false)))
    (hf : prob A (copies k f) ≤ 1 / 3) :
    Fintype.card W ≤ 18 * k := by
  have hc : (accepting f).card = 1 := by
    simpa [card_eq_one_iff_existsUnique, accepting] using hunique
  simpa [hc] using copy_count_lower_bound k f A hA h₀ hf

/-- Direct specialization to witnesses of `m` bits, with no rounding conventions. -/
theorem bitstring_copy_lower_bound (m k : ℕ) (f : (Fin m → Bool) → Bool)
    (hunique : ∃! w, f w = true)
    (A : Module.End ℂ (EuclideanSpace ℂ (Fin k → (Fin m → Bool) × Bool))) (hA : IsEffect A)
    (h₀ : 2 / 3 ≤ prob A (copies k (fun _ => false)))
    (hf : prob A (copies k f) ≤ 1 / 3) :
    2 ^ m ≤ 18 * k := by
  simpa [Fintype.card_fun] using unique_copy_lower_bound k f hunique A hA h₀ hf

end QGCT.Quantum
