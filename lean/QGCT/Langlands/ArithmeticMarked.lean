module

public import QGCT.Langlands.ArithmeticWireTransport
public import Mathlib.Algebra.BigOperators.Option

/-!
# Observing a verifier output and selected input coordinates

An extra label for the output converts the wire theorem to an exact
description of predicate recognition. Tests on input coordinates alone
carry no information about the predicate, so the relevant probes are
precisely the output twisted by parities of the marked coordinates.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {L : Type*}

/-- The label `none` records the output of a verifier, and `some i` its input at `i`. -/
def graphRow (f : (L → Bool) → Bool) (x : L → Bool) : Option L → Bool
  | none => f x
  | some i => x i

theorem walsh_graphRow (f : (L → Bool) → Bool) (x : L → Bool) (S : Finset L) :
    walsh (graphRow f x) S.insertNone = phaseSign (f x) * walsh x S := by
  rw [walsh, prod_insertNone]
  rfl

theorem parityProbe_graphRow (f : (L → Bool) → Bool) (S : Finset L) :
    parityProbe (graphRow f) S.insertNone = fun x => f x ^^ parityProbe id S x := by
  have hi : Function.Injective phaseSign := by
    intro a b
    cases a <;> cases b <;> norm_num [phaseSign]
  funext x
  apply hi
  rw [phaseSign_parityProbe, phaseSign_xor, phaseSign_parityProbe, walsh_graphRow]
  rfl

variable [Fintype L] [DecidableEq L]

/-- The unnormalized Fourier coefficient of the output sign. -/
def inputMoment (f : (L → Bool) → Bool) (S : Finset L) : ℂ :=
  ∑ x, phaseSign (f x) * walsh x S

theorem walshMoment_graphRow (f : (L → Bool) → Bool) (S : Finset L) :
    walshMoment (graphRow f) univ S.insertNone = inputMoment f S :=
  sum_congr rfl fun x _ => walsh_graphRow f x S

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

/-- The L-series obtained from the output twisted by the parity of `S`. -/
def inputL (f : (L → Bool) → Bool) (S : Finset L) : PowerSeries ℂ :=
  wireL h s (graphRow f) S.insertNone

theorem inputL_eq_probeL (f : (L → Bool) → Bool) (S : Finset L) :
    inputL h s f S = probeL h s (fun x => f x ^^ parityProbe id S x) := by
  rw [inputL, wireL, parityProbe_graphRow]

@[simp] theorem coeff_one_inputL (f : (L → Bool) → Bool) (S : Finset L) :
    coeff 1 (inputL h s f S) = (Nat.card k : ℂ) * inputMoment f S := by
  rw [inputL, coeff_one_wireL, walshMoment_graphRow]

theorem inputL_eq_iff_moment (f g : (L → Bool) → Bool) (S : Finset L) :
    inputL h s f S = inputL h t g S ↔ inputMoment f S = inputMoment g S := by
  rw [inputL, inputL, wireL_eq_iff_moment, walshMoment_graphRow, walshMoment_graphRow]

/-- Compare outputs after marking at most `d` of the input coordinates. -/
def InputAgreement (f g : (L → Bool) → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset L, S.card ≤ d → inputL h s f S = inputL h t g S

theorem inputAgreement_iff_wire (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s t f g d ↔ WireAgreement h s t (graphRow f) (graphRow g) (d+1) := by
  constructor
  · intro hh T hT
    by_cases ht : none ∈ T
    · have he := hh T.eraseNone (by rw [card_eraseNone_of_mem ht]; omega)
      rwa [inputL, inputL, insertNone_eraseNone, insert_eq_of_mem ht] at he
    · rw [wireL_eq_iff_moment]
      apply sum_congr rfl
      intro x _
      apply prod_congr rfl
      rintro (_|i) hi
      · exact (ht hi).elim
      · rfl
  · intro hh S hS
    exact hh S.insertNone (by rw [card_insertNone]; omega)

/-- An exact test in terms of permutations preserving the marked input coordinates. -/
theorem inputAgreement_iff_marked (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s t f g d ↔
      ∀ S : Finset L, S.card ≤ d → ∃ e : Equiv.Perm (L → Bool),
        ∀ x, f x = g (e x) ∧ ∀ i ∈ S, x i = e x i := by
  constructor
  · rw [inputAgreement_iff_wire, wireAgreement_iff_markedMatch]
    intro hh S hS
    obtain ⟨e,he⟩ := hh S.insertNone (by rw [card_insertNone]; omega)
    exact ⟨e, fun x => ⟨he x none none_mem_insertNone,
      fun i hi => he x (some i) (some_mem_insertNone.mpr hi)⟩⟩
  · intro hh S hS
    obtain ⟨e,he⟩ := hh S hS
    rw [inputL_eq_iff_moment]
    apply Fintype.sum_equiv e
    intro x
    rw [(he x).1]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi => congrArg phaseSign ((he x).2 i hi))

theorem inputAgreement_iff_transport (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s s f g d ↔ WireTransport h s (graphRow f) (graphRow g) (d+1) := by
  rw [inputAgreement_iff_wire, wireAgreement_iff_transport]

theorem inputAgreement_iff_boundedCycle (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s t f g d ↔
      BoundedCycleAgreement (d+1) (projectors ℂ (graphRow f)) (projectors ℂ (graphRow g)) := by
  rw [inputAgreement_iff_wire, wireAgreement_iff_boundedCycle]

theorem inputAgreement_iff_eq_of_full (f g : (L → Bool) → Bool) (d : ℕ)
    (hd : Fintype.card L ≤ d) : InputAgreement h s t f g d ↔ f = g := by
  rw [inputAgreement_iff_marked]
  constructor
  · intro hh
    obtain ⟨e,he⟩ := hh univ (by rwa [card_univ])
    funext x
    exact (he x).1.trans (congrArg g (funext fun i => ((he x).2 i (mem_univ i)).symm))
  · rintro rfl S _
    exact ⟨Equiv.refl _, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

end QGCT.Langlands.Arithmetic
