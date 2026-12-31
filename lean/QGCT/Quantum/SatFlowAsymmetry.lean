module

public import QGCT.Quantum.SatFlowLinear

/-!
# Permutation-sensitive reuse on the exact SAT tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

/-- One restriction for every dictionary, fixed before choosing any SAT
circuit. On at least half of these restrictions a linear circuit must
retain linearly many bits *inside* the orbits of the row symmetry. -/
theorem sat_orbits (a : ℕ) (hl : cutoff a ≤ L) :
    ∃ b, rate a < b ∧ L ≤ 13000*Count b ∧ 2^(Rows b) ≤ 2*(hard b).card ∧
    ∃ d : BitString (Span b) → BitString L, Projection d ∧ Specializes b d ∧
      (∀ x y, inventory x = inventory y → ∀ f,
        Prefix.sat.language.slice L (bind d f x) = Prefix.sat.language.slice L (bind d f y)) ∧
      ∀ C : Circuit signature L 1, ComputesSAT C → C.size ≤ a*L →
      ∀ f ∈ hard b, ((Count b / rate a : ℕ):ℝ) < orderInfo C d f ∧
        ∃ z, 2^(Count b / rate a) <
          ((block inventory z).image (sharedRecord C d f)).card ∧
          Count b / rate a < (variations C d f z).card ∧
          variations C d f z ⊆ (shared C).image Wire.gate := by
  obtain ⟨b,hb,h₀,h₁⟩ := large_scale hl
  obtain ⟨d,hp,hs⟩ := common_projection (by omega) h₀
  refine ⟨b,hb,h₁,hard_many _,d,hp,hs,fun _ _ h => Specializes.invariant hs h,?_⟩
  intro C hc hg f hf
  have hi := forced_order hb h₁ hp hs hc hf hg
  exact ⟨hi,orbit_witness hs hc hi⟩

/-- The lower bound also applies to any code that recovers the shared
transcript with the row multiset given for free. -/
theorem sat_code {a : ℕ} (hb : rate a < b) (hl : L ≤ 13000 * Count b)
    (hp : Projection d) (hs : Specializes b d) (hc : ComputesSAT C)
    (hf : f ∈ hard b) (hg : C.size ≤ a*L) {K : Type} (φ : BitString (Count b) → K)
    (hφ : ∀ x y, inventory x = inventory y → φ x = φ y →
      sharedRecord C d f x = sharedRecord C d f y) :
    ((Count b / rate a : ℕ):ℝ) < conditional φ inventory :=
  (forced_order hb hl hp hs hc hf hg).trans_le (compress hφ)

open Filter

theorem sat_asymmetry (a : ℕ) :
    ∀ᶠ L in atTop, ∃ b, L ≤ 13000*Count b ∧
    ∃ d : BitString (Span b) → BitString L, Projection d ∧ Specializes b d ∧
      ∀ C : Circuit signature L 1, ComputesSAT C → ∀ f ∈ hard b,
      (∀ z, (variations C d f z).card ≤ Count b / rate a) → a*L < C.size := by
  filter_upwards [eventually_ge_atTop (cutoff a)] with L hL
  obtain ⟨b,_,hl,_,d,hp,hs,_,h⟩ := sat_orbits a hL
  refine ⟨b,hl,d,hp,hs,?_⟩
  intro C hc f hf hvar
  exact lt_of_not_ge fun hg => (h C hc hg f hf).1.not_ge (order_support hvar)

end QGCT.Quantum.SatFlow
