module

public import QGCT.Quantum.SatTrailErasure

/-!
# Single-gate frequencies shared by tests of arbitrary dimensions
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

variable {d : ℝ}

structure Row (C : Circuit signature L 1) where
  atGate : Pins C → ℝ
  nonneg : ∀ w, 0 ≤ atGate w
  upper : ∀ w, atGate w ≤ 1

def Row.amount (r : Row C) := ∑ w ∈ signals C, r.atGate w

lemma Row.amount_nonneg (r : Row C) : 0 ≤ r.amount := sum_nonneg fun w _ => r.nonneg w

def row (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : BitString n → Finset (Pins C)) : Row C where
  atGate := exposure C e F
  nonneg _ := exposure_nonneg
  upper _ := exposure_freq.trans freq_le

lemma Schedule.amount (hf : Schedule C e (signals C) t univ F) :
    (row C e F).amount = uncertaintySum C e F := hf.uncertainty_eq.symm

/-- An abstract test can use a different input dimension, restriction
and request policy for every threshold. The shared circuit widths are
the only common data. -/
def Test (C : Circuit signature L 1) (d : ℝ) (i : ℕ) (r : Row C) :=
  d ≤ (Real.sqrt (termWidth C id (C.outputs 0)) +
    ∑ w ∈ signals C, Real.sqrt (width C id w) * r.atGate w) * Real.sqrt (scale i)

def Profile (C : Circuit signature L 1) (d : ℝ) (series : ℕ → Row C) :=
  ∀ i, Test C d i (series i)

lemma Schedule.test {i : ℕ} (hf : Schedule C e (signals C) (scale i) univ F)
    (hp : Projection e) (hd : d ≤ drift (response C e)) :
    Test C d i (row C e F) := hd.trans (hf.projected hp (scale_pos i))

lemma Scales.profile {series : ℕ → BitString n → Finset (Pins C)} (hf : Scales C e series)
    (hp : Projection e) (hg : response C e = parity n) :
    Profile C n (fun i => row C e (series i)) := by
  exact fun i => (hf i).test hp (by rw [hg];exact parity_sensitivity _)


end QGCT.Quantum.SatTrail
