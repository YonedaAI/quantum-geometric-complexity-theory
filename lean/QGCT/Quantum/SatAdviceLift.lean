module

public import QGCT.Quantum.SatAdviceMeasurement

/-!
# Lifting decoders with arbitrary input-dependent side information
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

lemma prior_eq {x y : BitString n} (hy : y ∈ prior C e R θ w x) :
    prior C e R θ w x = prior C e R θ w y := by
  obtain ⟨_,hxy,hg⟩ := mem_filter.mp hy
  ext z
  simp only [prior,mem_filter,hxy]
  constructor
  · rintro ⟨hz,ht,hs⟩
    exact ⟨hz,ht,fun u hu hr => (hg u hu hr).symm.trans (hs u hu hr)⟩
  · rintro ⟨hz,ht,hs⟩
    exact ⟨hz,ht,fun u hu hr => (hg u hu hr).trans (hs u hu hr)⟩

lemma prior_pair {x y : BitString n} (hy : y ∈ prior C e R θ w x)
    (he : σ y = σ x) : y ∈ prior C e R (fun z => (θ z,σ z)) w x := by
  obtain ⟨_,hθ,hg⟩ := mem_filter.mp hy
  simp only [prior,mem_filter,mem_univ,true_and,Prod.mk.injEq]
  exact ⟨⟨hθ,he.symm⟩,hg⟩

def exemplar (A : Finset (BitString n)) (σ : BitString n → J) (j : J) :=
  if h : ∃ x ∈ A, σ x = j then h.choose else 0

lemma exemplar_spec {x : BitString n} (hx : x ∈ A) (σ : BitString n → J) :
    exemplar A σ (σ x) ∈ A ∧ σ (exemplar A σ (σ x)) = σ x := by
  have he : ∃ y ∈ A, σ y = σ x := ⟨x,hx,rfl⟩
  rw [exemplar,dite_eq_left he]
  exact he.choose_spec

variable [Fintype J] [DecidableEq J]

/-- For an unrealized label/history combination the corresponding
block is arbitrary and never observed. -/
def lift (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (σ : BitString n → J)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (w : Pins C) (x : BitString n) :=
  choose fun j => decoder w (exemplar (prior C e R θ w x) σ j)

theorem lift_adaptive (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (σ : BitString n → J)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) :
    Adaptive C e R θ (lift C e R θ σ decoder) := by
  intro w _ x y hy
  unfold lift
  rw [prior_eq hy]

lemma lift_prob (hc : Adaptive C e R (fun x => (θ x,σ x)) decoder)
    (hw : w ∈ R) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ) (x : BitString n) :
    (lift C e R θ σ decoder w x).densityProb (labeled ρ σ x) true =
      (decoder w x).densityProb (ρ x) true := by
  have hx : x ∈ prior C e R θ w x := mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ _ => rfl⟩
  obtain ⟨hy,hσ⟩ := exemplar_spec hx σ
  rw [lift,choose_prob,← hc w hw x _ (prior_pair hy hσ)]

lemma lift_shortfall (hc : Adaptive C e R (fun x => (θ x,σ x)) decoder)
    (hP : P ⊆ R) (ρ : BitString n → Matrix (D × Y) (D × Y) ℂ)
    (p : BitString n → ℝ) (lo hi : ℝ) :
    shortfall C e (labeled ρ σ) (lift C e R θ σ decoder) lo hi p P =
      shortfall C e ρ decoder lo hi p P := by
  unfold shortfall SatAdaptive.total debt
  refine congrArg (· / energy p univ) (sum_congr rfl fun w hw => sum_congr rfl fun x _ => ?_)
  simp only [deficit,lift_prob hc (hP hw)]


end QGCT.Quantum.SatAdvice
