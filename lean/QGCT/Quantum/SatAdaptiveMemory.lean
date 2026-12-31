module

public import QGCT.Quantum.SatAdaptiveFibers

/-!
# Entanglement-assisted quantum memory with possible prior leakage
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

/-- A private register may be arbitrarily large. Its marginal may be
chosen separately for every public input. -/
def Private (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (θ : BitString n → I) :=
  ∀ x y, θ x = θ y → privateState ρ x = privateState ρ y

omit [DecidableEq D] in
lemma Private.zero (h : Private ρ θ) (p : BitString n → ℝ) :
    knowledge (privateState ρ) p θ = 0 := by
  unfold knowledge
  suffices ht : ∀ i, chi (privateState ρ) p (block θ i) = 0 by simp [ht]
  intro i
  rcases (block θ i).eq_empty_or_nonempty with he|⟨y,hy⟩
  · exact chi_zero _ (by simp [he,energy])
  exact known (v:=privateState ρ y)
    (fun x hx => h x y ((mem_block.mp hx).trans (mem_block.mp hy).symm)) p

theorem leakage (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (p : BitString n → ℝ) (θ : BitString n → I) :
    knowledge ρ p θ ≤ knowledge (privateState ρ) p θ + 2*s := by
  rcases (energy_nonneg p univ).eq_or_lt with he|he
  · simp [knowledge,← he]
  have ht := sum_le_sum (s:=univ) (fun i _ => transmitted hρ hs p (block θ i))
  rw [sum_add_distrib,← mul_sum,energies] at ht
  rw [knowledge,knowledge,div_le_iff₀ he,add_mul,div_mul_cancel₀ _ he.ne']
  exact ht

lemma Private.size (h : Private ρ θ) (hρ : ∀ x, IsDensityMatrix (ρ x))
    (hs : Fintype.card D ≤ 2^s) (p : BitString n → ℝ) : knowledge ρ p θ ≤ 2*s := by
  simpa only [h.zero,zero_add] using leakage hρ hs p θ

/-- Penalty for requesting recovery with thresholds 1/3 and 2/3. -/
def price (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (decoder : Pins C → BitString n → POVM Bool (D × Y))
    (p : BitString n → ℝ) (P : Finset (Pins C)) (s : ℕ) :=
  36 * Real.log 2 * s + 24 * shortfall C e ρ decoder (1/3) (2/3) p P

lemma price_nonneg : 0 ≤ price C e ρ decoder p P s :=
  add_nonneg (by positivity) (mul_nonneg (by norm_num) shortfall_nonneg)

/-- Reused memory faces a single information budget, even if a
different measurement is chosen for each gate and for each history. -/
theorem entangled (hw : Witness W p) (hp : Projection e)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s) (hr : Private ρ θ)
    (hc : Adaptive C e R θ decoder) (hP : P ⊆ R) (hz : Determines C e R P θ) :
    crossingMass W p (record C e R) θ ^ 2 ≤
      expected C e R P θ p * price C e ρ decoder p P s := by
  have h := recovery hw hp hρ (lo:=1/3) (hi:=2/3) (by norm_num) hc hP hz
  have hu := mul_le_mul_of_nonneg_left (hr.size hρ hs p)
    (mul_nonneg (expected_nonneg (C:=C) (e:=e) (R:=R) (P:=P) (θ:=θ) (p:=p))
      (show 0 ≤ Real.log 2 by positivity))
  unfold price
  linarith only [h,hu]


end QGCT.Quantum.SatAdaptive
