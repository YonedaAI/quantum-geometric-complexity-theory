module

public import QGCT.Quantum.SatAdviceCapacity

/-!
# Deleting every request that the available history already resolves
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

/-- A request remains unresolved precisely when both Boolean values
occur among the inputs compatible with this public history. -/
def openAt (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I) (w : Pins C) (x : BitString n) :=
  ¬ ∃ b, ∀ y ∈ prior C e R θ w x, observe C e w y = b

lemma openAt_iff {x y : BitString n} (hy : y ∈ prior C e R θ w x) :
    openAt C e R θ w x ↔ openAt C e R θ w y := by
  rw [openAt,openAt,prior_eq hy]

lemma determined {x y : BitString n} (hy : y ∈ prior C e R θ w x)
    (h : ¬ openAt C e R θ w x) : observe C e w x = observe C e w y := by
  obtain ⟨b,hb⟩ := not_not.mp h
  exact (hb x (mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ _ => rfl⟩)).trans (hb y hy).symm

def patch (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) (w : Pins C) (x : BitString n) :=
  if openAt C e R θ w x then decoder w x else POVM.const (observe C e w x)

/-- The decoder itself only needs a causality condition on histories
where both possible gate values still occur. -/
def OnDemand (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I)
    (decoder : Pins C → BitString n → POVM Bool (D × Y)) :=
  ∀ w ∈ R, ∀ x, openAt C e R θ w x →
    ∀ y ∈ prior C e R θ w x, decoder w x = decoder w y

lemma patched (hc : OnDemand C e R θ decoder) : Adaptive C e R θ (patch C e R θ decoder) := by
  intro w hw x y hy
  unfold patch
  rw [← propext (openAt_iff hy)]
  split
  · exact hc w hw x ‹_› y hy
  rw [determined hy ‹_›]

/-- Deficits are billed only on unresolved requests. -/
lemma deficit_patch (hρ : ∀ x, IsDensityMatrix (ρ x))
    (w : Pins C) (x : BitString n) (R : Finset (Pins C)) (e : BitString n → BitString L)
    (θ : BitString n → I) (decoder : Pins C → BitString n → POVM Bool (D × Y)) :
    deficit C e ρ (patch C e R θ decoder) (1/3) (2/3) w x =
      if openAt C e R θ w x then deficit C e ρ decoder (1/3) (2/3) w x else 0 := by
  unfold deficit patch
  split
  · rfl
  cases observe C e w x <;>
    norm_num [POVM.const,POVM.densityProb,(hρ x).trace_eq_one]

lemma open_subset (hz : Determines C e R P θ) (hw : w ∈ R)
    {x : BitString n} (h : openAt C e R θ w x) : w ∈ P :=
  by_contra fun hn => h ⟨observe C e w x,
    fun y hy => (hz w hw hn x y (mem_filter.mp hy).2.1).symm⟩


end QGCT.Quantum.SatAdvice
