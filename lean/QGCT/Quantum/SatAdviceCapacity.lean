module

public import QGCT.Quantum.SatAdviceLift

/-!
# Classical hints, quantum leakage, and arbitrary signal reuse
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

variable [Fintype I] [Fintype J]

/-- The helper may depend arbitrarily on the input. The circuit cost
is assessed on the original public fibers. -/
theorem recover (hw : Witness W p) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (θ x,σ x)))
    (hc : Adaptive C e R (fun x => (θ x,σ x)) decoder)
    (hP : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤ expected C e R P θ p *
      (18 * Real.log 2 * fresh p σ θ + price C e ρ decoder p P s) := by
  have h := recovery hw hp (labeled_density hρ σ) (lo:=1/3) (hi:=2/3)
    (by norm_num) (lift_adaptive C e R θ σ decoder) hP hz
  rw [lift_shortfall hc hP] at h
  have hu := mul_le_mul_of_nonneg_left (labeled_le hρ hs hr p)
    (mul_nonneg (expected_nonneg (C:=C) (e:=e) (R:=R) (P:=P) (θ:=θ) (p:=p))
      (show 0 ≤ Real.log 2 by positivity))
  unfold SatAdaptive.price
  linarith only [h,hu]

theorem shared (hw : Residual W θ (response C e)) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (θ x,σ x)))
    (hc : Adaptive C e (signals C) (fun x => (θ x,σ x)) decoder) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ reads C e *
      (18 * Real.log 2 * fresh p σ θ + price C e ρ decoder p (signals C) s + 1) := by
  have hk := keep_residual hw (record C e (signals C))
  have ha : Residual (keep W (record C e (signals C))) (record C e (signals C))
      (response C e) := ⟨hk.toCapacity,fun x y h => congrArg Prod.snd (hk.same x y h),hk.opposite⟩
  have hd := output_price hp ha p
  have hz := recover (scaled_witness hw.toCapacity p) hp hρ hs hr hc Subset.rfl
    (fun _ h he => (he h).elim)
  have he := decompose p (record C e (signals C)) hw.same
  have hn : 0 ≤ 18 * Real.log 2 * fresh p σ θ + price C e ρ decoder p (signals C) s :=
    add_nonneg (mul_nonneg (by positivity) (fresh_nonneg _ _ _)) price_nonneg
  rw [he]
  exact (sq_add expected_nonneg (Nat.cast_nonneg _) hn zero_le_one hz
    (hd.trans_eq (mul_one _).symm)).trans
    (mul_le_mul_of_nonneg_right (expected_shared hp C θ p) (add_nonneg hn zero_le_one))


end QGCT.Quantum.SatAdvice
