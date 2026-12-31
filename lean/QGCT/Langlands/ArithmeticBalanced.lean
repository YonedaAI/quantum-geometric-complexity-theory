module

public import QGCT.Langlands.ArithmeticVerifier
public import QGCT.BooleanSemantics.BalancedPhase

/-!
# An arithmetic comparison for balanced Boolean functions

The representation in its labeled basis determines every row of the
truth table. After passing to conjugacy or to Euler factors, a balanced
lift agrees with the first projection, even for all tests of the tail
and output. The row relabeling is common to every test and every
finite base field. No implementation cost for that relabeling is
included in the arithmetic data.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix FiniteField Cslib Cslib.Circuits QGCT.BooleanSemantics
open Cslib.Circuits.Boolean (interpretation)
open scoped PowerSeries.WithPiTopology

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- In a fixed basis the representation still records the whole table. -/
theorem verifierParameter_eq_iff {W : Type*} [Fintype W] [DecidableEq W] (f g : W → Bool) :
    verifierParameter k p f = verifierParameter k p g ↔ f = g := by
  refine ⟨fun h => ?_, congrArg (verifierParameter k p)⟩
  have hm := congrArg (fun ρ : Gal(Extension k p 2 / k) →* GL W ℂ => (ρ (frob k p 2)).val) h
  rw [verifierParameter_frob, verifierParameter_frob] at hm
  funext i
  have he := congrArg (fun A : Matrix W W ℂ => A i i) hm
  cases hf : f i <;> cases hg : g i <;> first | rfl | norm_num [Phase.matrix, hf, hg] at he

variable {n : ℕ}

/-- A test may read the whole tail and the value of the function. -/
def tailTest (test : BitString n → Bool → Bool) (g : BooleanFunction (n + 1)) :
    BooleanFunction (n + 1) := fun x => test (Fin.tail x) (g x)

theorem balanced_conjugate (f : BooleanFunction n) (test : BitString n → Bool → Bool)
    (σ : Gal(Extension k p 2 / k)) :
    rowChange (rowInvolution f) * verifierParameter k p (tailTest test (firstBit n)) σ *
      (rowChange (rowInvolution f))⁻¹ =
      verifierParameter k p (tailTest test (balancedLift f)) σ := by
  refine (conjugate_iff_frob k p 2 _ _ _).mpr ?_ σ
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, verifierParameter_frob, verifierParameter_frob,
    rowChange_phase]
  apply congrArg Phase.matrix
  funext x
  change test (Fin.tail (rowInvolution f x)) (firstBit n (rowInvolution f x)) =
    test (Fin.tail x) (balancedLift f x)
  rw [firstBit_rowInvolution]
  exact congrArg (fun y => test y (balancedLift f x)) (Fin.tail_cons _ _)

/-- Simultaneous comparisons for every test, including the identity
test on the output. -/
structure BalancedArithmeticData (f : BooleanFunction n) : Prop where
  distinct : verifierParameter k p (firstBit n) ≠ verifierParameter k p (balancedLift f)
  conjugate : ∀ (test : BitString n → Bool → Bool) (σ : Gal(Extension k p 2 / k)),
    rowChange (rowInvolution f) * verifierParameter k p (tailTest test (firstBit n)) σ *
      (rowChange (rowInvolution f))⁻¹ =
      verifierParameter k p (tailTest test (balancedLift f)) σ
  local_eq : ∀ (test : BitString n → Bool → Bool) (P : Place k),
    inverseFactor (verifierParameter k p (tailTest test (firstBit n))
      (localFrob k p 2 P)).val (degree P) =
    inverseFactor (verifierParameter k p (tailTest test (balancedLift f))
      (localFrob k p 2 P)).val (degree P)
  global_eq : ∀ test : BitString n → Bool → Bool,
    affineL (Nat.card k) (Phase.matrix (tailTest test (firstBit n))) =
      affineL (Nat.card k) (Phase.matrix (tailTest test (balancedLift f)))

theorem balanced_arithmetic_data {f : BooleanFunction n} (h : firstBit n ≠ balancedLift f) :
    BalancedArithmeticData k p f := by
  refine ⟨(verifierParameter_eq_iff k p _ _).not.mpr h, balanced_conjugate k p f, ?_, ?_⟩
  · intro test P
    rw [← balanced_conjugate k p f test, inverseFactor_conjugate]
  · intro test
    rw [phase_affineL_eq_iff_count Nat.card_pos.ne', ← verifier_conjugate_iff_count k p]
    exact ⟨_, balanced_conjugate k p f test⟩

universe u

/-- A single hard table works over every finite base field, with a
common permutation of rows for the entire family of tests. -/
theorem exists_balanced_arithmetic_separation (hn : 6 ≤ n) :
    ∃ f : BooleanFunction n, IsBalancedTable (firstBit n) ∧ IsBalancedTable (balancedLift f) ∧
      complexity interpretation (single (firstBit n)) = 0 ∧
      2 ^ n / (4 * n) < complexity interpretation (single (balancedLift f)) ∧
      ∀ (K : Type u) [Field K] [Fintype K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ],
        BalancedArithmeticData K ℓ f := by
  obtain ⟨f,hf⟩ := exists_hard_balancedLift hn
  refine ⟨f, firstBit_balanced n, balancedLift_balanced f, firstBit_complexity n, hf,
    fun K _ _ ℓ _ _ => balanced_arithmetic_data K ℓ ?_⟩
  intro h
  rw [← h, firstBit_complexity] at hf
  exact (Nat.not_lt_zero _) hf

end QGCT.Langlands.Arithmetic
