module

public import QGCT.Quantum.SatConditionalDecompose

/-!
# Combining reusable controls with arbitrary coherent signal access
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}

variable [Fintype I]

variable {X Z : Type*} [Fintype X] [Fintype Z]
    {D : Process (BitString n) X Z}
lemma residual_subtract {a b c d : ℝ} (he : a = b+c)
    (hc : c^2 ≤ d^2) (hd : 0 ≤ d) :
    (max 0 (|a| - d))^2 ≤ b^2 := by
  have ht : |c| ≤ d := (sq_le_sq.mp hc).trans_eq (abs_of_nonneg hd)
  have hu : max 0 (|a| - d) ≤ |b| := max_le (abs_nonneg _)
    (sub_le_iff_le_add.mpr (he ▸ (abs_add_le _ _).trans (add_le_add_right ht _)))
  exact (pow_le_pow_left₀ (le_max_left _ _) hu 2).trans_eq (sq_abs _)

/-- Auxiliary information θ is entirely free. The additional observations
from the shared DAG pay their conditional information. The quantum process
can depend on both observations and can probe arbitrary computed signals. -/
theorem forecast_controlled (hw : Residual W θ h) (hp : Projection e)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hs : P ⊆ R) (hz : Determines C e R P θ)
    (hq : Uniform D (controls θ C e R) M T)
    (hu : D.Public (controls θ C e R) T) (hg : D.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt M))^2 ≤
      expected C e R P θ p * min (fresh p (record C e R) θ) (risk C e P f p) := by
  have hk := (keep_residual hw (record C e R)).quantum p hq hu hg
  have he : quotient (keep W (record C e R)) p ^ 2 ≤ (36*T*Real.sqrt M)^2 := by
    rwa [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (residual_subtract (decompose p (record C e R) hw.same) he (by positivity)).trans
    ((scaled_witness hw.toCapacity p).forecast hp hc hs hz)

theorem adaptive_controlled (hw : Residual W θ h) (hp : Projection e)
    (hs : P ⊆ R) (hz : Determines C e R P θ)
    (hq : Uniform D (controls θ C e R) M T)
    (hu : D.Public (controls θ C e R) T) (hg : D.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt M))^2 ≤
      expected C e R P θ p * fresh p (record C e R) θ := by
  have ha := forecast_controlled (f:=fun _ _ => 0) hw hp (fun _ _ _ _ _ => rfl) hs hz hq hu hg p
  exact ha.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) expected_nonneg)

theorem controlled (hw : Residual W θ h) (hp : Projection e)
    (hs : P ⊆ R) (hz : Determines C e R P θ)
    (hq : Uniform D (controls θ C e R) M T)
    (hu : D.Public (controls θ C e R) T) (hg : D.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt M))^2 ≤
      (∑ w ∈ P, cost C e R w : ℕ) * fresh p (record C e R) θ :=
  (adaptive_controlled hw hp hs hz hq hu hg p).trans
    (mul_le_mul_of_nonneg_right (expected_le hp _ _ _ _) (fresh_nonneg _ _ _))

theorem controlled_roots (hw : Residual W θ h) (hp : Projection e)
    (hq : Uniform D (controls θ C e (roots C)) M T)
    (hu : D.Public (controls θ C e (roots C)) T) (hg : D.Decides T h)
    (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt M))^2 ≤
      reads C e * fresh p (record C e (roots C)) θ :=
  (controlled hw hp Subset.rfl (fun _ h he => (he h).elim) hq hu hg p).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (roots_cost _ _)) (fresh_nonneg _ _ _))

omit [Fintype X] in
theorem forecast_input (hw : Residual W θ h) (hp : Projection e)
    {f : Pins C → BitString n → ℝ} (hc : Causal C e R θ f)
    (hs : P ⊆ R) (hz : Determines C e R P θ)
    {D : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, D.oracle t = e)
    (hu : D.Public (controls θ C e R) T) (hg : D.Decides T h)
    (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T))^2 ≤
      expected C e R P θ p * min (fresh p (record C e R) θ) (risk C e P f p) := by
  have hm : Uniform D (controls θ C e R) 1 T := by
    intro t ht i _
    obtain ⟨F,hF,hg⟩ := input_formula hp i
    refine ⟨F,hF.trans ?_,fun x _ => ?_⟩
    · change inputCost e i ≤ 1
      unfold inputCost
      split <;> omega
    simp [hq _ ht,hg]
  simpa using forecast_controlled hw hp hc hs hz hm hu hg p

omit [Fintype X] in
theorem controlled_input (hw : Residual W θ h) (hp : Projection e)
    {D : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, D.oracle t = e)
    (hu : D.Public (controls θ C e (roots C)) T) (hg : D.Decides T h)
    (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T))^2 ≤
      reads C e * fresh p (record C e (roots C)) θ := by
  have ha := forecast_input (f:=fun _ _ => 0) hw hp (fun _ _ _ _ _ => rfl) Subset.rfl
    (fun _ h he => (he h).elim) hq hu hg p
  exact ha.trans (mul_le_mul
    ((expected_le hp _ _ _ _).trans (Nat.cast_le.mpr (roots_cost _ _)))
    (min_le_left _ _) (le_min (fresh_nonneg _ _ _) risk_nonneg) (Nat.cast_nonneg _))

end QGCT.Quantum.SatConditional
