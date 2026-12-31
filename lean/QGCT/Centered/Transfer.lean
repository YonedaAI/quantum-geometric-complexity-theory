module

public import QGCT.Centered.Circuits

/-!
# The open nonuniform obligation as a single arithmetic rank gap
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Centered

open Cslib Cslib.Complexity Cslib.Encoding Cslib.Circuits Cslib.Circuits.Boolean
variable {m : ℕ}

abbrev Family := (m : ℕ) → Legal m

def measured (U : Family) (L : Language Bool) (m : ℕ) := (U m).net {L.slice m}

/-- One family works for every language, with no effectiveness or size
claim for obtaining the marks. -/
theorem all_slices :
    ∃ U : Family, ∀ L : Language Bool, ∀ m, measured U L m =
      complexity interpretation (single (L.slice m)) := by
  choose U hu using exact_circuits
  exact ⟨U,fun L m => hu m (L.slice m)⟩

theorem polynomial_iff (L : Language Bool) :
    L ∈ PPolyOn encBits ↔ ∀ U : Family, PolynomiallyBounded (measured U L) := by
  constructor
  · intro h U
    exact price_polynomial_of_PPoly h (fun m => (U m).price)
  · intro h
    apply (PPoly_iff_all_prices L).mpr
    intro p
    choose U _ hu using fun m => encode_price (p m)
    have he : measured U L = slicePrice p L := funext fun m => hu m {L.slice m}
    rw [← he]
    exact h U

def Gap (q : ℕ) := ∃ (d : Description) (U : Family),
  ¬ PolynomiallyBounded (measured U (Pairing.detected q d))

theorem transfer (q : ℕ) (hq : q ≠ 0) : YonedaAI.StrongerGoal ↔ Gap q := by
  rw [YonedaAI.detector_price q hq]
  constructor
  · rintro ⟨d,p,hp⟩
    choose U _ hu using fun m => encode_price (p m)
    refine ⟨d,U,?_⟩
    have he : measured U (Pairing.detected q d) = slicePrice p (Pairing.detected q d) :=
      funext fun m => hu m _
    rwa [he]
  · rintro ⟨d,U,hu⟩
    exact ⟨d,fun m => (U m).price,hu⟩

theorem sufficient {q : ℕ} (hq : q ≠ 0) (h : Gap q) : YonedaAI.UniformGoal :=
  YonedaAI.sufficient (YonedaAI.nonuniform_contract.mp ((transfer q hq).mpr h))
end QGCT.Centered
