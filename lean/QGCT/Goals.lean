module

public import QGCT.Pairing.Transfer
public import QGCT.TraceRank.Barrier

/-!
# Exact statements and the unresolved obligation

The propositions are definitions of research targets. The implications
below keep all unproved mathematical hypotheses explicit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YonedaAI

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean QGCT

def UniformGoal : Prop := P encBits ≠ NP encBits

def StrongerGoal : Prop := ¬ NP encBits ⊆ PPolyOn encBits

def MissingPriceBound : Prop :=
  ∃ (d : Description) (p : Prices), ¬ PolynomiallyBounded (slicePrice p d.language)

theorem uniform_contract :
    UniformGoal ↔ ∃ d : Description, Alignment.moves d ∉ P encBits :=
  Alignment.uniform_goal

theorem nonuniform_contract : StrongerGoal ↔ MissingPriceBound := by
  unfold StrongerGoal MissingPriceBound
  simpa only [Alignment.moves_eq] using Alignment.nonuniform_goal

theorem sufficient (h : MissingPriceBound) : UniformGoal :=
  P_ne_NP_of_priceSeparation (priceSeparation_iff.mpr (nonuniform_contract.mpr h))

theorem sound (d : Description) (p : Prices) (h : d.language ∈ PPolyOn encBits) :
    PolynomiallyBounded (slicePrice p d.language) :=
  price_polynomial_of_PPoly h p

theorem all_detectors_iff (q : ℕ) (hq : q ≠ 0) :
    (∀ d : Description, Pairing.detected q d ∈ P encBits) ↔ P encBits = NP encBits := by
  simp_rw [Pairing.detected_eq hq]
  have hu := uniform_contract
  simp_rw [Alignment.moves_eq, UniformGoal] at hu
  exact (not_iff_not.mp (by push Not; exact hu.symm))

theorem uniform_detector (q : ℕ) (hq : q ≠ 0) :
    UniformGoal ↔ ∃ d : Description, Pairing.detected q d ∉ P encBits := by
  simp_rw [Pairing.detected_eq hq]
  simpa only [Alignment.moves_eq] using uniform_contract

theorem detector_price (q : ℕ) (hq : q ≠ 0) :
    StrongerGoal ↔ ∃ (d : Description) (p : Prices),
      ¬ PolynomiallyBounded (slicePrice p (Pairing.detected q d)) := by
  simp_rw [Pairing.detected_eq hq]
  exact nonuniform_contract

end YonedaAI
