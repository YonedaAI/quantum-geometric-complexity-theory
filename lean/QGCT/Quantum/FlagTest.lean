module

public import QGCT.Quantum.Measurement

/-!
# A matching linear-copy upper bound

The test is independent of the unknown predicate. It declares the all-rejecting
case if every measured flag is zero, and has one-sided error on every predicate.
-/

@[expose] public section

noncomputable section

open Cslib.Quantum (tensorPowerState tensorPowerState_apply norm_tensorPowerState)
open Finset

namespace QGCT.Quantum

variable {ι W : Type*} [Fintype ι] [Fintype W]

/-- Measuring the same basis event on each factor and requiring all outcomes to
pass gives the product of the one-copy probabilities. -/
theorem prob_select_all (k : ℕ) (keep : ι → Bool) (x : EuclideanSpace ℂ ι) :
    prob (select fun u : Fin k → ι => decide (∀ j, keep (u j) = true))
        (tensorPowerState k x) = (prob (select keep) x) ^ k := by
  have h : select (fun u : Fin k → ι => decide (∀ j, keep (u j) = true))
      (tensorPowerState k x) = tensorPowerState k (select keep x) := by
    apply PiLp.ext
    intro u
    simp [prod_ite_zero]
  rw [prob_select, h, norm_tensorPowerState, prob_select, ← pow_mul, ← pow_mul,
    mul_comm k 2]

/-- Declare the zero predicate exactly when every flag is zero. -/
def zeroFlagTest (W : Type*) (k : ℕ) : Module.End ℂ (EuclideanSpace ℂ (Fin k → W × Bool)) :=
  select fun u : Fin k → W × Bool => decide (∀ j, (!(u j).2) = true)

theorem zeroFlagTest_projection (k : ℕ) : (zeroFlagTest W k).IsSymmetricProjection :=
  select_projection _

theorem zeroFlagTest_isEffect (k : ℕ) : IsEffect (zeroFlagTest W k) := select_isEffect _

/-- Exact probability of declaring zero on any predicate, including when `k = 0`. -/
theorem zeroFlagTest_prob [Nonempty W] (k : ℕ) (f : W → Bool) :
    prob (zeroFlagTest W k) (copies k f) =
      (1 - ((accepting f).card : ℝ) / Fintype.card W) ^ k := by
  have h : select (fun u : W × Bool => !u.2) = 1 - select Prod.snd := by
    apply LinearMap.ext
    intro x
    apply PiLp.ext
    rintro ⟨w, b⟩
    cases b <;> simp
  exact (prob_select_all k (fun u : W × Bool => !u.2) (verifierState f)).trans (by
    rw [h, prob_compl, verifierState_unit, one_pow, born_probability])

theorem zeroFlagTest_certain [Nonempty W] (k : ℕ) :
    prob (zeroFlagTest W k) (copies k (fun _ => false)) = 1 := by
  rw [zeroFlagTest_prob]
  simp [accepting]

/-- The upper bound holds simultaneously for all nonempty accepting sets. -/
theorem zeroFlagTest_miss_le [Nonempty W] (k : ℕ) (f : W → Bool)
    (hf : ∃ w, f w = true) :
    prob (zeroFlagTest W k) (copies k f) ≤ Real.exp (-(k : ℝ) / Fintype.card W) := by
  have hn : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (1 : ℝ) ≤ (accepting f).card := by
    have h : (accepting f).Nonempty := by simpa [accepting, Finset.Nonempty] using hf
    exact_mod_cast card_pos.mpr h
  have hu : ((accepting f).card : ℝ) / Fintype.card W ≤ 1 := by
    rw [div_le_iff₀ hn, one_mul]
    exact_mod_cast card_le_univ _
  rw [zeroFlagTest_prob, show -(k : ℝ) / Fintype.card W =
    (k : ℝ) * (-1 / Fintype.card W) by ring, Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hu) _ _
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [neg_div]
  linarith only [div_le_div_of_nonneg_right hc hn.le]

/-- With `k ≥ |W| log 3` copies the same test succeeds with probability at
least two thirds on the zero predicate and on every nonzero predicate. -/
theorem zeroFlagTest_suffices [Nonempty W] (k : ℕ)
    (hk : (Fintype.card W : ℝ) * Real.log 3 ≤ k) :
    prob (zeroFlagTest W k) (copies k (fun _ => false)) = 1 ∧
      ∀ f : W → Bool, (∃ w, f w = true) → prob (zeroFlagTest W k) (copies k f) ≤ 1 / 3 := by
  refine ⟨zeroFlagTest_certain k, fun f hf => (zeroFlagTest_miss_le k f hf).trans ?_⟩
  have hn : 0 < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ Real.exp (-Real.log 3) := by rw [Real.exp_le_exp, div_le_iff₀ hn]; linarith
    _ = 1 / 3 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

end QGCT.Quantum
