module

public import QGCT.Langlands.ArithmeticProbe

/-!
# Labeled wires through the constant-field Euler product

One parity twist per subset suffices. The first coefficient gives
the corresponding Walsh moment, so marked pattern multiplicities
are recovered by finite Fourier inversion. The exact recognition
threshold for all labels is the same as for twisted tensor tests
of bounded cycle length.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField PowerSeries Finset QGCT.GeometricComplexity
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    {W L : Type*} [Fintype W] [DecidableEq W] (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- A probe of all signs on a chosen set of wires. -/
def wireL (f : W → L → Bool) (S : Finset L) : PowerSeries ℂ :=
  probeL h s (parityProbe f S)

@[simp] theorem coeff_one_wireL (f : W → L → Bool) (S : Finset L) :
    coeff 1 (wireL h s f S) = (Nat.card k : ℂ) * walshMoment f univ S := by
  rw [wireL, coeff_one_probeL, trace_parityProbe]

/-- The global coefficients recover every empirical joint count on the
marked wires by an explicit sum. -/
theorem wireL_inversion (f : W → L → Bool) (S : Finset L) (b : L → Bool) :
    ∑ T ∈ S.powerset, coeff 1 (wireL h s f T) * walsh b T =
      (Nat.card k : ℂ) * ((2 : ℂ) ^ S.card * #{w | ∀ i ∈ S, f w i = b i}) := by
  simp_rw [coeff_one_wireL, _root_.mul_assoc]
  rw [← mul_sum, walsh_inversion]

theorem wireL_eq_iff_moment (f g : W → L → Bool) (S : Finset L) :
    wireL h s f S = wireL h t g S ↔ walshMoment f univ S = walshMoment g univ S := by
  rw [wireL, wireL, probeL_eq_iff_coeff, coeff_one_probeL, coeff_one_probeL,
    trace_parityProbe, trace_parityProbe]
  exact ⟨mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), congrArg _⟩

/-- Agreement for all probes through a given number of marked wires. -/
def WireAgreement (f g : W → L → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset L, S.card ≤ d → wireL h s f S = wireL h t g S

theorem wireAgreement_iff_markedMatch (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s t f g d ↔ MarkedMatch f g d := by
  simp only [WireAgreement, wireL_eq_iff_moment, walshAgreement_iff_markedMatch]

theorem wireAgreement_iff_jointCount (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s t f g d ↔
      ∀ S : Finset L, S.card ≤ d → jointCount f univ S = jointCount g univ S := by
  simp only [WireAgreement, wireL_eq_iff_moment, walshAgreement_iff_jointCount]

theorem wireAgreement_iff_boundedCycle (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s t f g d ↔ BoundedCycleAgreement d (projectors ℂ f) (projectors ℂ g) := by
  rw [wireAgreement_iff_jointCount, boundedCycleAgreement_iff, tracesAgreeThrough_projectors_iff]

theorem wireAgreement_iff_euler (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s t f g d ↔
      ∀ S : Finset L, S.card ≤ d →
        (∏' P : Place k, (probeFactor h s (parityProbe f S) P)⁻¹) =
          (∏' P : Place k, (probeFactor h t (parityProbe g S) P)⁻¹) := by
  simp only [WireAgreement, wireL, probe_euler_product]

/-- The matching permutations for the different sets of marked wires
can be replaced by a single permutation below this dimension threshold. -/
theorem wireAgreement_iff_perm (f g : W → L → Bool) (d : ℕ) (hsize : Fintype.card W < 2 ^ d) :
    WireAgreement h s t f g d ↔ ∃ e : Equiv.Perm W, ∀ x, f x = g (e x) := by
  rw [wireAgreement_iff_boundedCycle, boundedCycleAgreement_iff_copyConjugate _ _ _ hsize,
    copyConjugate_projectors_iff]

/-- Exact cutoff even when the labels number only `d+1`. -/
theorem universal_wire_recognition_iff (W : Type*) [Fintype W] [DecidableEq W] (d : ℕ) :
    (∀ f g : W → Option (Fin d) → Bool,
      WireAgreement h s t f g d → ∃ e : Equiv.Perm W, ∀ x, f x = g (e x)) ↔
    Fintype.card W < 2 ^ d := by
  simp_rw [wireAgreement_iff_boundedCycle, ← copyConjugate_projectors_iff (R := ℂ)]
  exact universal_bounded_cycle_recognition_iff d

end QGCT.Langlands.Arithmetic
