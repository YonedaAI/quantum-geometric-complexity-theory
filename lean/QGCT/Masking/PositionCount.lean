module

public import QGCT.Masking.PositionCountUpper

/-!
# Sharp count of universal short probes

The same count threshold holds from two different directions. The
lower bound permits every statistic of the complete translated word
on each polynomial-size pool. For sufficiency one unsigned scalar
per pool, evaluated at the canonical order, already reconstructs
by a majority of polynomially many translated variants.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter

namespace Positions

variable {a : ℕ → ℕ} {P : Pools}

theorem of_half_order (he : ∀ n, Scalar.SubsetReconstructs (n+2) (halfOrder n) (P n)) :
    PreservesSize P ∧ PreservesPrice P := by
  have hp : Reconstructible P :=
    ⟨fun n => n+2,by fun_prop,Eventually.of_forall fun n => (he n).tensor.profiles⟩
  exact hp.preserves

theorem width_of_half_order (hw : ∀ n, ∀ U ∈ P n, U.card ≤ 2*halfOrder n) :
    PolynomialWidth P := by
  have hh : PolynomiallyBounded (fun n : ℕ => 2*(n+1)) := by fun_prop
  apply hh.mono_of_le
  intro n
  exact Finset.sup_le fun U hu => (hw n U hu).trans (Nat.mul_le_mul_left _ (order_bound n))

/-- An envelope 2^O(a) for the number of polynomial-size pools is
possible precisely when a is at least of order n²/log n. -/
theorem polynomial_width_iff (a : ℕ → ℕ) :
    (∃ P : Pools, CountBound a P ∧ PolynomialWidth P ∧
      (PreservesSize P ∨ PreservesPrice P)) ↔ CountScale a := by
  constructor
  · rintro ⟨P,ha,hp,he⟩
    exact ha.required hp he
  intro ha
  exact ⟨_,Scalar.short_count_bound ha,Scalar.short_polynomial,
    Or.inl (of_half_order Scalar.short_reconstructs).1⟩

/-- The same exponent suffices with at most 2·halfOrder positions
in each query, each used once and all with positive coefficients. -/
theorem short_count_iff (a : ℕ → ℕ) :
    (∃ P : Pools, CountBound a P ∧
      (∀ n, ∀ U ∈ P n, U.card ≤ 2*halfOrder n) ∧
      ∀ n, Scalar.SubsetReconstructs (n+2) (halfOrder n) (P n)) ↔ CountScale a := by
  constructor
  · rintro ⟨P,ha,hw,he⟩
    exact ha.required (width_of_half_order hw) (Or.inl (of_half_order he).1)
  intro ha
  exact ⟨_,Scalar.short_count_bound ha,fun _ _ hu => Scalar.short_width hu,
    Scalar.short_reconstructs⟩

theorem short_probe_gap (hp : PolynomialWidth P)
    (hs : ∀ C : ℕ, ∀ᶠ n in atTop, C * familyBits (P n) * digits n < n^2) :
    ∃ f g : Tables, (∀ n, Matches (P n) (f n) (g n)) ∧
      (∀ n, size (g n) ≤ budget n) ∧
      ∀ s : ℕ → ℕ, PolynomiallyBounded s → (∀ᶠ n in atTop, budget n ≤ s n) →
        ∀ᶠ n in atTop, TestGap (P n) (f n) (s n) :=
  test_gap_of_growth (too_few hp hs)

end Positions

end QGCT.Masking
