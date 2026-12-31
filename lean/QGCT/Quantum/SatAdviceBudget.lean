module

public import QGCT.Quantum.SatAdviceDemand

/-!
# Entropy and communication after adaptive deletion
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

def budget (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (σ : BitString n → J)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (p : BitString n → ℝ) (s : ℕ) :=
  18 * Real.log 2 * (fresh p σ θ + 2*s) +
    24 * failure C e R (fun x => (θ x,σ x)) ρ decoder p

omit [Fintype J] in
lemma budget_nonneg : 0 ≤ budget C e R θ σ ρ decoder p s :=
  add_nonneg (mul_nonneg (by positivity) (add_nonneg (fresh_nonneg _ _ _) (by positivity)))
    (mul_nonneg (by norm_num) failure_nonneg)

omit [Fintype J] in
lemma budget_eq (hρ : ∀ x, IsDensityMatrix (ρ x))
    (R : Finset (Pins C)) (e : BitString n → BitString L) (θ : BitString n → I)
    (σ : BitString n → J) (decoder : Pins C → BitString n → POVM Bool (D × Y))
    (p : BitString n → ℝ) (s : ℕ) :
    budget C e R θ σ ρ decoder p s = 18 * Real.log 2 * fresh p σ θ +
      price C e ρ (patch C e R (fun x => (θ x,σ x)) decoder) p R s := by
  rw [budget,SatAdaptive.price,failure_eq hρ]
  ring

lemma budget_le (hz : Determines C e R P (fun x => (θ x,σ x)))
    (hc : Reliable C e ρ decoder P) (hb : Fintype.card J ≤ 2^b)
    (p : BitString n → ℝ) (s : ℕ) :
    budget C e R θ σ ρ decoder p s ≤ 18 * Real.log 2 * (b + 2*s) := by
  rw [budget,failure_zero hz hc,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (fresh_card _ _ _ hb) _) (by positivity)

theorem discharge (hw : Residual W θ (response C e)) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (θ x,σ x)))
    (hc : OnDemand C e (signals C) (fun x => (θ x,σ x)) decoder) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ reads C e * (budget C e (signals C) θ σ ρ decoder p s + 1) := by
  rw [budget_eq hρ]
  exact shared hw hp hρ hs hr (patched hc) p

/-- The helper is supplied to the gate decoder. The subsequent query
process receives the public data and all true selected gates. -/
theorem raw (hw : Residual W θ h) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ (fun x => (θ x,σ x))) (hc : OnDemand C e R (fun x => (θ x,σ x)) decoder)
    {Z : Type*} [Fintype Z] {Q : Process (BitString n) (Fin L) Z}
    (hq : ∀ t < T, Q.oracle t = e)
    (hu : Q.Public (controls θ C e R) T) (hg : Q.Decides T h) (p : BitString n → ℝ) :
    (max 0 (|quotient W p| - 36*T))^2 ≤ expected C e R R θ p * budget C e R θ σ ρ decoder p s := by
  have hm : Uniform Q (controls θ C e R) 1 T := by
    intro t ht i _
    obtain ⟨F,hF,hg⟩ := input_formula hp i
    refine ⟨F,hF.trans ?_,fun x _ => ?_⟩
    · change inputCost e i ≤ 1
      unfold inputCost
      split <;> omega
    simp [hq _ ht,hg]
  have hk := (keep_residual hw (record C e R)).quantum p hm hu hg
  have he : quotient (keep W (record C e R)) p ^ 2 ≤ (36*T)^2 := by
    simpa [mul_pow] using hk
  rw [budget_eq hρ]
  exact (residual_subtract (decompose p (record C e R) hw.same) he (by positivity)).trans
    (recover (scaled_witness hw.toCapacity p) hp hρ hs hr (patched hc)
      Subset.rfl (fun _ h he => (he h).elim))


end QGCT.Quantum.SatAdvice
