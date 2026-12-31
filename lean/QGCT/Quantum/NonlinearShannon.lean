module

public import QGCT.Quantum.NonlinearEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Shannon bits on the genuinely nonlinear gate traces
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Nonlinear

open QGCT.Quantum.Echo

variable {I : Type} {P Q R : (I → Bool) → Bool}
    {x y z : I → Bool} {b c : Bool}

open scoped Classical


variable {S F R' : Finset ((I → Bool) → Bool)}

variable [Fintype I] {K : Type} {θ : (I → Bool) → K} {h d : ℕ}

/-- Joint Shannon entropy in bits, as the expected information content
on a uniform selector. A record occurring c times has probability c/U. -/
def shannon (θ : (I → Bool) → K) : ℝ :=
  (∑ x, Real.log ((volume I : ℝ) / (cell θ (θ x)).card)) /
    ((volume I : ℝ)*Real.log 2)

lemma entropy_iff (θ : (I → Bool) → K) (h : ℕ) :
    EntropyAtMost θ h ↔ shannon θ ≤ h := by
  have hu : 0 < (volume I : ℝ) := by exact_mod_cast volume_pos I
  have hc (x) : 0 < ((cell θ (θ x)).card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨x,cell_iff.mpr rfl⟩ : 0 < (cell θ (θ x)).card)
  have hp : 0 < ∏ x, ((cell θ (θ x)).card : ℝ) := prod_pos fun x _ => hc x
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : EntropyAtMost θ h ↔
      (volume I : ℝ)^volume I ≤ (2:ℝ)^(h*volume I) * ∏ x, ((cell θ (θ x)).card : ℝ) := by
    unfold EntropyAtMost
    norm_cast
  rw [he,← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) hp.ne',Real.log_pow,Real.log_prod (fun x _ => (hc x).ne'),
    shannon,div_le_iff₀ (mul_pos hu h₂)]
  simp_rw [Real.log_div hu.ne' (hc _).ne']
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  change _ ↔ (volume I : ℝ)*Real.log (volume I) - _ ≤ _
  constructor <;> intro e <;> linarith only [e]

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {m r k A d : ℕ} {C : Circuit signature (m*m) 1} {H : Finset (Fin C.size)}

open Filter

theorem shannon_lower (d A : ℕ) :
    ∀ᶠ m in atTop, ∀ C : Circuit signature (m*m) 1,
    C.Computes interpretation (single (directedHamiltonian m)) → C.size ≤ A*(m*m) →
    ∃ D : Distant C (depth m), (allowance (A*d+1) A (m*m) : ℝ) <
      shannon (vector D.test C (high D.test C d)) := by
  filter_upwards [high_entropy d A] with m hi C hc hg
  obtain ⟨D,hD⟩ := hi C hc hg
  exact ⟨D,lt_of_not_ge fun e => hD ((entropy_iff _ _).mpr e)⟩


end QGCT.Quantum.Nonlinear
