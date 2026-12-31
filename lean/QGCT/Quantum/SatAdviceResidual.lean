module

public import QGCT.Quantum.SatAdviceBudget

/-!
# Arbitrary advice and deletions on one dense SAT projection
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdvice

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
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

variable [Fintype J]

theorem layout (π : Layout n k r) (hp : Projection e) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (π.view false x,σ x)))
    (hc : OnDemand C e (signals C) (fun x => (π.view false x,σ x)) decoder) :
    (2*(k:ℝ))^2 ≤ reads C e *
      (budget C e (signals C) (π.view false) σ ρ decoder (fun _ => 1) s + 1) := by
  have hw : Residual (translated (π.view false) (π.mask false) (fun _ => 1))
      (π.view false) (response C e) := by rw [hg]; exact (π.packing false).residual _
  rw [← all_hidden π,retained_eq]
  exact (discharge hw hp hρ hs hr hc _)

theorem reliable (π : Layout n k r) (hp : Projection e) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (π.view false x,σ x)))
    (hc : OnDemand C e (signals C) (fun x => (π.view false x,σ x)) decoder)
    (hz : Determines C e (signals C) P (fun x => (π.view false x,σ x)))
    (hd : Reliable C e ρ decoder P) (hb : Fintype.card J ≤ 2^b) :
    (2*(k:ℝ))^2 ≤ (2*C.size+1) * (18 * Real.log 2 * (b + 2*s) + 1) := by
  have h := layout π hp hg hρ hs hr hc
  exact h.trans (mul_le_mul (by exact_mod_cast reads_bound C e)
    (add_le_add_left (budget_le hz hd hb _ s) _)
    (add_nonneg budget_nonneg zero_le_one) (by positivity))

theorem preprocessing (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (π.view false x,σ x)))
    (hc : OnDemand C e R (fun x => (π.view false x,σ x)) decoder)
    {Z : Type*} [Fintype Z] {B : (Record k r × (↥R → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e R) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ expected C e R R (π.view false) (fun _ => 1) *
      budget C e R (π.view false) σ ρ decoder (fun _ => 1) s := by
  rw [← all_hidden π,retained_eq]
  refine le_trans ?_ (raw ((π.packing false).residual _) hp hρ hs hr hc
    (fun _ _ => rfl) (controlled_public B _) (controlled_decides hd he) _)
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le_max le_rfl (sub_le_sub (le_abs_self _) le_rfl)) _

theorem shared_queries (π : Layout n k r) (hp : Projection e)
    (he : ∀ x, Table L (e x) = parity n x)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (π.view false x,σ x)))
    (hc : OnDemand C e (signals C) (fun x => (π.view false x,σ x)) decoder)
    {Z : Type*} [Fintype Z]
    {B : (Record k r × (↥(signals C) → Bool)) → BitAlgorithm L Z}
    (hd : Decides e (controls (π.view false) C e (signals C)) B T (Table L) (1/3)) :
    (max 0 (2*(k:ℝ) - 36*T))^2 ≤ paid C e (signals C) *
      budget C e (signals C) (π.view false) σ ρ decoder (fun _ => 1) s := by
  have hu := expected_le hp (signals C) (signals C) (π.view false) (fun _ => 1)
  rw [signal_cost] at hu
  exact (preprocessing π hp he hρ hs hr hc hd).trans (mul_le_mul_of_nonneg_right hu budget_nonneg)


end QGCT.Quantum.SatAdvice
