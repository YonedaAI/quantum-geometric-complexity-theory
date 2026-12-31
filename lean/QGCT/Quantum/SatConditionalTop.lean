module

public import QGCT.Quantum.SatConditionalActual

/-!
# Conditional uncertainty in the shared gates of actual SAT circuits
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

variable {r : ℕ} {Z : Type*} [Fintype Z] {f : Pins C → BitString n → ℝ}

/-- Arbitrary circuit preprocessing followed by coherent probes to the
original SAT input. The preprocessing need not itself decide anything. -/
theorem preprocessing (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hf : Causal C e R (π.view false) f) (hs : P ⊆ R) (hz : Determines C e R P (π.view false))
    {B : (Record k r × (↥R → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e R) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ expected C e R P (π.view false) (fun _ => 1) *
      min (conditional (record C e R) (π.view false)) (risk C e P f (fun _ => 1)) := by
  rw [← all_hidden π,retained_eq,← fresh_ones]
  refine le_trans ?_ (forecast_input ((π.packing false).residual _) hp hf hs hz
    (fun _ _ => rfl) (controlled_public B _) (controlled_decides hd he) _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (le_abs_self _) le_rfl)) _

theorem shared_queries (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hf : Causal C e (signals C) (π.view false) f)
    {B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
      min (conditional (record C e (signals C)) (π.view false))
        (risk C e (signals C) f (fun _ => 1)) := by
  have hu := expected_le hp (signals C) (signals C) (π.view false) (fun _ => 1)
  rw [signal_cost] at hu
  have hl := preprocessing π hp he hf Subset.rfl (fun _ h he => (he h).elim) hd
  rw [← fresh_ones] at hl ⊢
  exact hl.trans (mul_le_mul_of_nonneg_right hu (le_min (fresh_nonneg _ _ _) risk_nonneg))

/-- A single projection works simultaneously for all Boolean DAGs,
all real-valued causal predictors, and all controlled coherent probes.
Only actual shared gates, with arbitrary reuse, are forecast. -/
theorem sat_causal (hl : 78000 ≤ L) :
    ∃ (n k r : ℕ) (π : Layout n k r) (e : BitString n → BitString L),
      0 < k ∧ n = 6*k+r ∧ r < 6 ∧ L ≤ 13000*n ∧ Projection e ∧
      (∀ x, Table L (e x) = parity n x) ∧
      ∀ (C : Circuit signature L 1) (f : Pins C → BitString n → ℝ),
        Causal C e (signals C) (π.view false) f →
        (ComputesSAT C → (2*(k:ℝ))^2 ≤ reads C e *
          (min (conditional (record C e (signals C)) (π.view false))
            (risk C e (signals C) f (fun _ => 1)) + 1)) ∧
        (∀ (Z : Type) [Fintype Z] (B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z)
            (T : ℕ),
          Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3) →
          (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
            min (conditional (record C e (signals C)) (π.view false))
              (risk C e (signals C) f (fun _ => 1))) := by
  obtain ⟨n,hn,e,hp,he⟩ := dense_projection (show 6740 ≤ L by omega)
  obtain ⟨π⟩ := has_layout n
  refine ⟨n,n/6,n%6,π,e,by omega,by omega,by omega,hn,hp,he,?_⟩
  intro C f hf
  exact ⟨fun h => layout_forecast π hp (h.response_eq he) hf,
    fun _ _ _ _ h => shared_queries π hp he hf h⟩


end QGCT.Quantum.SatConditional
