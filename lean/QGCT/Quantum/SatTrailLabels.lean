module

public import QGCT.Quantum.SatTrailRecovery

/-!
# Quantum memory and arbitrary helper labels on the recovered paths
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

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

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

open SatAdaptive Cslib.Quantum

variable {D Y : Type} [Fintype D] [DecidableEq D] [Fintype Y] [DecidableEq Y]
    {ρ : BitString n → Matrix (D × Y) (D × Y) ℂ}
    {read : Pins C → BitString n → J → POVM Bool (D × Y)}

lemma fresh_unit (σ : BitString n → J) :
    fresh (ones n) σ (fun _ => ()) = entropy σ := by
  unfold ones
  rw [fresh_ones]
  simp [conditional,block,entropy]

lemma knowledge_unit (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (p : BitString n → ℝ) :
    knowledge ρ p (fun _ => ()) = chi ρ p univ / energy p univ := by
  simp [knowledge,block]

variable [Fintype J] [DecidableEq J]

lemma labeled_entropy (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) :
    chi (SatAdvice.labeled ρ σ) (ones n) univ / energy (ones n) univ ≤ entropy σ + 2*s := by
  have hm : Private ρ (fun x => ((),σ x)) := fun x y h => hr x y (congrArg Prod.snd h)
  rw [← knowledge_unit,← fresh_unit]
  exact SatAdvice.labeled_le hρ hs hm _

def failure (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (read : Pins C → BitString n → J → POVM Bool (D × Y))
    (F : BitString n → Finset (Pins C)) :=
  missed C e ρ (fun w x => read w x (σ x)) (ones n) univ F / energy (ones n) univ

lemma measured (C : Circuit signature L 1) (e : BitString n → BitString L)
    (σ : BitString n → J) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (read : Pins C → BitString n → J → POVM Bool (D × Y))
    (F : BitString n → Finset (Pins C)) :
    missed C e (SatAdvice.labeled ρ σ) (fun w x => SatAdvice.choose (read w x)) (ones n) univ F /
      energy (ones n) univ = failure C e σ ρ read F := by
  simp only [failure,missed,levy,deficit,SatAdvice.choose_prob]

theorem Schedule.advice (hf : Schedule C e R t univ F) (hp : Projection e)
    (ht : 1 ≤ t) (hg : response C e = parity n)
    (hρ : ∀ x, IsDensityMatrix (ρ x)) (hs : Fintype.card D ≤ 2^s)
    (hr : Private ρ σ) (hc : Responsive C e read univ F) :
    (n:ℝ)^2 ≤ average C e F *
      (1 + 18 * Real.log 2 * (entropy σ + 2*s) + 24 * failure C e σ ρ read F) := by
  have h : Responsive C e (fun w x => SatAdvice.choose (read w x)) univ F :=
    fun x hx w hw y hy => congrArg SatAdvice.choose (hc x hx w hw y hy)
  have hi := hf.parity_recovery hp ht hg (SatAdvice.labeled_density hρ σ) h
  rw [supply,add_div,add_div,div_self (unit_pos _).ne',mul_div_assoc,mul_div_assoc,measured] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left
      (labeled_entropy hρ hs hr) (by positivity)) _) _) average_nonneg)


end QGCT.Quantum.SatTrail
