module

public import QGCT.Quantum.SatAdaptiveGain

/-!
# Quantum recovery given all earlier true observations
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

variable {H : Type} [Fintype H] [DecidableEq H]
    {ρ : BitString n → Matrix H H ℂ} {decoder : Pins C → BitString n → POVM Bool H}
    {lo hi : ℝ}

/-- Each request chooses a separate joint measurement. True values of
all earlier observations and unrestricted public information are free.
There is no assumption of simultaneous or nondestructive decoding. -/
def Adaptive (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (θ : BitString n → I)
    (decoder : Pins C → BitString n → POVM Bool H) :=
  ∀ w ∈ R, ∀ x y, y ∈ prior C e R θ w x → decoder w x = decoder w y

lemma Adaptive.fixed (hc : Adaptive C e R θ decoder) (hw : w ∈ R)
    (hi : ∀ x ∈ A, ∀ y ∈ A, θ x = θ y)
    (hs : ∀ u ∈ R, u.rank < w.rank → ∃ c, ∀ x ∈ A, observe C e u x = c) :
    ∃ a, ∀ x ∈ A, decoder w x = a := by
  rcases A.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · exact ⟨decoder w 0,by simp [h]⟩
  refine ⟨decoder w y,fun x hx => hc w hw x y (mem_filter.mpr
    ⟨mem_univ _,hi _ hx _ hy,fun u hu hr => ?_⟩)⟩
  obtain ⟨c,hc⟩ := hs u hu hr
  exact (hc x hx).trans (hc y hy).symm

/-- Amount by which the acceptance probability misses its threshold. -/
def deficit (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (w : Pins C) (x : BitString n) :=
  let u := (decoder w x).densityProb (ρ x) true
  max 0 (if observe C e w x then hi - u else u - lo)

def debt (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (p : BitString n → ℝ) (w : Pins C) (A : Finset (BitString n)) :=
  ∑ x ∈ A, p x ^ 2 * deficit C e ρ decoder lo hi w x

def total (C : Circuit signature L 1) (e : BitString n → BitString L)
    (ρ : BitString n → Matrix H H ℂ) (decoder : Pins C → BitString n → POVM Bool H)
    (lo hi : ℝ) (p : BitString n → ℝ) (P : Finset (Pins C)) (A : Finset (BitString n)) :=
  ∑ w ∈ P, debt C e ρ decoder lo hi p w A

lemma debt_nonneg : 0 ≤ debt C e ρ decoder lo hi p w A :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_max_left _ _)

lemma total_nonneg : 0 ≤ total C e ρ decoder lo hi p P A :=
  sum_nonneg fun _ _ => debt_nonneg

lemma total_join (hd : Disjoint B U) : total C e ρ decoder lo hi p P (B ∪ U) =
    total C e ρ decoder lo hi p P B + total C e ρ decoder lo hi p P U := by
  simp only [total,debt,sum_union hd,sum_add_distrib]

lemma total_step (hw : w ∈ P) : total C e ρ decoder lo hi p P A =
    total C e ρ decoder lo hi p (P.erase w) A + debt C e ρ decoder lo hi p w A :=
  (sum_erase_add _ _ hw).symm


end QGCT.Quantum.SatAdaptive
