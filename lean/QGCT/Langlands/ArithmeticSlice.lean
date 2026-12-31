module

public import QGCT.Langlands.ArithmeticInvolution
public import QGCT.BooleanSemantics.MaskedProfiles

/-!
# Labeled arithmetic tests and exact input slices

The equivalences hold for every pair of coset sections. Local equality
for all Boolean tests of the marked wires is equivalent to the existence
of slice-preserving involutions on the input cube.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open scoped PowerSeries.WithPiTopology

variable {W L : Type*} [Fintype W] [DecidableEq W]
variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- Equality for every local determinant and every Boolean test
depending only on the indicated number of marked wires. -/
def LocalAgreement (f g : W → L → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset L, S.card ≤ d → ∀ a, Reads S a → ∀ P : Place k,
    probeFactor h s (a ∘ f) P = probeFactor h t (a ∘ g) P

theorem wireAgreement_iff_local (f g : W → L → Bool) (d : ℕ) :
    WireAgreement h s t f g d ↔ LocalAgreement h s t f g d := by
  constructor
  · intro hh S hS a ha
    obtain ⟨e,he⟩ := (wireAgreement_iff_markedMatch h s t f g d).mp hh S hS
    rw [← probeL_eq_iff_local, probeL_eq_iff_count]
    apply card_equiv e
    intro x
    simp [Quantum.accepting, ha _ _ (he x)]
  · intro hh S hS
    rw [wireL, wireL, probeL_eq_iff_local]
    have hp (u : W → L → Bool) : parityProbe id S ∘ u = parityProbe u S := rfl
    have he := hh S hS _ (reads_parity S)
    rwa [hp,hp] at he

theorem localAgreement_iff_euler (f g : W → L → Bool) (d : ℕ) :
    LocalAgreement h s t f g d ↔
      ∀ S : Finset L, S.card ≤ d → ∀ a, Reads S a →
        (∏' P : Place k, (probeFactor h s (a ∘ f) P)⁻¹) =
          (∏' P : Place k, (probeFactor h t (a ∘ g) P)⁻¹) := by
  simp only [LocalAgreement, probe_euler_product, probeL_eq_iff_local]

open Cslib QGCT.BooleanSemantics

variable {n : ℕ}

/-- For Boolean predicates the optimal involutions give the circuit-side
notion of indistinguishable slices. -/
theorem inputAgreement_iff_sameSlices (f g : BooleanFunction n) (d : ℕ) :
    InputAgreement h s t f g d ↔ ∀ S, S.card ≤ d → SameSlices S f g := by
  constructor
  · intro hh S hS
    obtain ⟨e,hi,he⟩ := hh.involutive h s t S hS
    exact ⟨e,hi,funext fun x => (he x).1,funext fun x =>
      funext fun i => (he x).2.1 i.val i.property⟩
  · intro hh
    rw [inputAgreement_iff_marked]
    intro S hS
    obtain ⟨e,hi,he,hv⟩ := hh S hS
    refine ⟨e,fun x => ⟨?_,fun i hi => (congrFun (congrFun hv x) ⟨i,hi⟩).symm⟩⟩
    have he' := congrFun he (e x)
    rwa [Function.comp_apply,hi] at he'

theorem sameSlices_iff_local (f g : BooleanFunction n) (d : ℕ) :
    (∀ S, S.card ≤ d → SameSlices S f g) ↔
      LocalAgreement h s t (graphRow f) (graphRow g) (d + 1) := by
  rw [← inputAgreement_iff_sameSlices h s t, inputAgreement_iff_wire, wireAgreement_iff_local]

theorem sameSlices_iff_transport (f g : BooleanFunction n) (d : ℕ) :
    (∀ S, S.card ≤ d → SameSlices S f g) ↔
      WireTransport h s (graphRow f) (graphRow g) (d + 1) := by
  rw [← inputAgreement_iff_sameSlices h s s, inputAgreement_iff_transport]

end QGCT.Langlands.Arithmetic
