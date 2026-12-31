module

public import QGCT.Quantum.SatAdaptiveMemory

/-!
# Unrestricted DAG readout prices and coherent input probes
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatAdaptive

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

open SatConditional Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ} {decoder : Pins C → BitString n → POVM Bool (D × Y)}
    {lo hi : ℝ}

variable [Fintype I]

/-- The output itself is not a requested label. Only gates that the
circuit actually reuses are recovered. -/
theorem shared (hw : Residual W θ (response C e)) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ θ)
    (hc : Adaptive C e (signals C) θ decoder) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - Real.sqrt (debit C e (signals C) (C.outputs 0))))^2 ≤
      expected C e (signals C) (signals C) θ p * price C e ρ decoder p (signals C) s ∧
    quotient W p ^ 2 ≤ reads C e * (price C e ρ decoder p (signals C) s + 1) := by
  have hk := keep_residual hw (record C e (signals C))
  have ha : Residual (keep W (record C e (signals C))) (record C e (signals C))
      (response C e) := ⟨hk.toCapacity,fun x y h => congrArg Prod.snd (hk.same x y h),hk.opposite⟩
  have hd := output_price hp ha p
  have hz := entangled (scaled_witness hw.toCapacity p) hp hρ hs hr hc Subset.rfl
    (fun _ h he => (he h).elim)
  have he := decompose p (record C e (signals C)) hw.same
  constructor
  · exact (residual_subtract he (hd.trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)).symm)
      (Real.sqrt_nonneg _)).trans hz
  rw [he]
  exact (sq_add expected_nonneg (Nat.cast_nonneg _) price_nonneg zero_le_one hz
    (hd.trans_eq (mul_one _).symm)).trans
    (mul_le_mul_of_nonneg_right (expected_shared hp C θ p) (add_nonneg price_nonneg zero_le_one))

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- The decoding bound also applies to preprocessing. Once all true
observations are supplied, the subsequent coherent process may depend
on them arbitrarily. -/
theorem probes (hw : Residual W θ h) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ θ)
    (hc : Adaptive C e R θ decoder) (hP : P ⊆ R) (hz : Determines C e R P θ)
    {Q : Process (BitString n) X Z}
    (hq : Uniform Q (controls θ C e R) M T)
    (hu : Q.Public (controls θ C e R) T) (hg : Q.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T*Real.sqrt M))^2 ≤
      expected C e R P θ p * price C e ρ decoder p P s := by
  have hk := (keep_residual hw (record C e R)).quantum p hq hu hg
  have he : quotient (keep W (record C e R)) p ^ 2 ≤ (36*T*Real.sqrt M)^2 := by
    rwa [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (residual_subtract (decompose p (record C e R) hw.same) he (by positivity)).trans
    (entangled (scaled_witness hw.toCapacity p) hp hρ hs hr hc hP hz)

omit [Fintype X] in
theorem raw (hw : Residual W θ h) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ θ)
    (hc : Adaptive C e R θ decoder) (hP : P ⊆ R) (hz : Determines C e R P θ)
    {Q : Process (BitString n) (Fin L) Z} (hq : ∀ t < T, Q.oracle t = e)
    (hu : Q.Public (controls θ C e R) T) (hg : Q.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T))^2 ≤ expected C e R P θ p * price C e ρ decoder p P s := by
  have hm : Uniform Q (controls θ C e R) 1 T := by
    intro t ht i _
    obtain ⟨F,hF,hg⟩ := input_formula hp i
    refine ⟨F,hF.trans ?_,fun x _ => ?_⟩
    · change inputCost e i ≤ 1
      unfold inputCost
      split <;> omega
    simp [hq _ ht,hg]
  simpa using probes hw hp hρ hs hr hc hP hz hm hu hg p


end QGCT.Quantum.SatAdaptive
