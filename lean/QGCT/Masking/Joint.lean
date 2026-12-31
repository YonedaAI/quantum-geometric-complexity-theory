module

public import QGCT.Masking.Translation
public import QGCT.Langlands.ArithmeticSinglePlace

/-!
# Joint arithmetic tests of translated rows

Index the rows by translations and the wires by points of the cube.
The same permutation must work on every wire of a fixed marked set.
Fourier inversion and removal of repetitions identify this test with
the entire list of translated sign tensors up to the marking budget.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped PowerSeries.WithPiTopology

variable {n d : ℕ}

/-- The truth table as viewed from every possible origin. -/
def translates (f : BooleanFunction n) (a x : BitString n) : Bool := f (shift a x)

theorem translates_walsh (f : BooleanFunction n) (S : Finset (BitString n)) :
    walshMoment (translates f) univ S =
      (moment f (fun i => (S.equivFin.symm i).val) : ℂ) := by
  rw [moment, Complex.ofReal_sum]
  apply sum_congr rfl
  intro a _
  rw [walsh, Complex.ofReal_prod, ← prod_coe_sort]
  apply Fintype.prod_equiv S.equivFin
  intro i
  simp only [Equiv.symm_apply_apply,translates]
  cases f (shift a i.val) <;> simp [phaseSign,sign]

theorem agreement_iff_markedMatch (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ MarkedMatch (translates f) (translates g) d := by
  constructor
  · intro ha
    apply (walshAgreement_iff_markedMatch _ _ _).mp
    intro S hS
    rw [translates_walsh,translates_walsh,ha _ hS]
  intro hm ℓ hℓ xs
  have hS : (univ.image xs).card ≤ d :=
    card_image_le.trans ((by simp : (univ : Finset (Fin ℓ)).card ≤ ℓ).trans hℓ)
  obtain ⟨e,he⟩ := hm _ hS
  exact Fintype.sum_equiv e _ _ fun a => prod_congr rfl fun i _ =>
    congrArg sign (he a _ (mem_image_of_mem xs (mem_univ i)))

theorem agreement_iff_cycles (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ BoundedCycleAgreement d
      (projectors ℂ (translates f)) (projectors ℂ (translates g)) := by
  rw [agreement_iff_markedMatch, ← walshAgreement_iff_markedMatch,
    walshAgreement_iff_boundedCycle]

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem agreement_iff_wires (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ WireAgreement h s t (translates f) (translates g) d := by
  rw [wireAgreement_iff_markedMatch, agreement_iff_markedMatch]

theorem agreement_iff_euler (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ ∀ S : Finset (BitString n), S.card ≤ d →
      (∏' P : Place K, (probeFactor h s (parityProbe (translates f) S) P)⁻¹) =
        (∏' P : Place K, (probeFactor h t (parityProbe (translates g) S) P)⁻¹) := by
  rw [agreement_iff_wires h s t, wireAgreement_iff_euler]

theorem agreement_iff_simultaneous (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ ∀ S : Finset (BitString n), S.card ≤ d →
      SimultaneousFrob h s (translates f) (translates g) S := by
  rw [agreement_iff_wires h s s, wireAgreement_iff_simultaneous]

theorem agreement_iff_odd_place (f g : BooleanFunction n) (d : ℕ)
    {P : Place K} (hp : Odd (degree P)) :
    Agreement f g d ↔ ∀ S : Finset (BitString n), S.card ≤ d →
      probeFactor h s (parityProbe (translates f) S) P =
        probeFactor h t (parityProbe (translates g) S) P := by
  rw [odd_place_iff_simultaneous h s t _ _ _ hp, agreement_iff_simultaneous h s]

/-- For each marked set, one copy-preserving conjugator transports
the induced actions of all Boolean functions of the marked wires. -/
theorem agreement_iff_transport (f g : BooleanFunction n) (d : ℕ) :
    Agreement f g d ↔ WireTransport h s (translates f) (translates g) d := by
  rw [agreement_iff_wires h s s, wireAgreement_iff_transport]

end QGCT.Masking
