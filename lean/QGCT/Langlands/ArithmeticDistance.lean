module

public import QGCT.Langlands.ArithmeticMarked

/-!
# A distance obstruction for indistinguishable truth tables

The common accepting and rejecting inputs may be cancelled before
applying the joint moment bound. Both asymmetric differences then
have size at least `2^d` for a collision through order `d`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

variable {W L : Type*} [Fintype W]

/-- Inputs accepted by the first function and rejected by the second. -/
def excess (f g : W → Bool) : Finset W := univ.filter fun x => f x = true ∧ g x = false

/-- Hamming distance of the full truth tables. -/
def tableDistance (f g : W → Bool) : ℕ := #{x | f x ≠ g x}

theorem tableDistance_eq (f g : W → Bool) :
    tableDistance f g = (excess f g).card + (excess g f).card := by
  simp only [tableDistance, excess, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases f x <;> cases g x <;> simp

variable [Fintype L] [DecidableEq L]

theorem inputMoment_sub (f g : (L → Bool) → Bool) (S : Finset L) :
    inputMoment f S - inputMoment g S =
      2 * (walshMoment id (excess g f) S - walshMoment id (excess f g) S) := by
  simp only [inputMoment, walshMoment, id_eq, excess, sum_filter, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro x _
  cases f x <;> cases g x <;> simp [phaseSign] <;> ring

theorem exists_jointCount_ne_excess {f g : (L → Bool) → Bool} (hne : f ≠ g) :
    ∃ S, jointCount id (excess f g) S ≠ jointCount id (excess g f) S := by
  by_contra! hh
  apply hne
  funext x
  have he := patternCount_eq_of_jointCount_eq id id _ _ hh x univ
  simp only [id_eq, mem_univ, forall_const, ← funext_iff, Finset.filter_eq'] at he
  cases hf : f x <;> cases hg : g x <;> simp [excess, hf, hg] at he ⊢

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

theorem inputAgreement_iff_excess (f g : (L → Bool) → Bool) (d : ℕ) :
    InputAgreement h s t f g d ↔
      ∀ S : Finset L, S.card ≤ d →
        walshMoment id (excess f g) S = walshMoment id (excess g f) S := by
  simp only [InputAgreement, inputL_eq_iff_moment]
  refine forall_congr' fun S => imp_congr_right fun _ => ?_
  rw [← sub_eq_zero, inputMoment_sub, mul_eq_zero, sub_eq_zero, or_iff_right (by norm_num), eq_comm]

theorem InputAgreement.excess_joint {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) (S : Finset L) (hS : S.card ≤ d) :
    jointCount id (excess f g) S = jointCount id (excess g f) S :=
  pattern_eq_of_walsh id id _ _ S (fun T hT =>
    (inputAgreement_iff_excess h s t f g d).mp hh T ((card_le_card hT).trans hS))
      (fun _ => true)

theorem InputAgreement.excess_eq {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) : (excess f g).card = (excess g f).card := by
  simpa using hh.excess_joint h s t ∅ (by simp)

theorem InputAgreement.excess_lower {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) (hne : f ≠ g) : 2 ^ d ≤ (excess f g).card :=
  two_pow_le_card_of_jointCount_ne id id _ _ d (hh.excess_joint h s t)
    (exists_jointCount_ne_excess hne)

/-- Distinct predicates with identical arithmetic data through order `d`
must differ on at least `2^(d+1)` truth table entries. -/
theorem InputAgreement.distance_lower {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) (hne : f ≠ g) : 2 ^ (d + 1) ≤ tableDistance f g := by
  rw [pow_succ, tableDistance_eq, ← hh.excess_eq h s t]
  have := hh.excess_lower h s t hne
  omega

/-- A sparse verifier is determined even among unrestricted competitors. -/
theorem InputAgreement.eq_of_sparse {f g : (L → Bool) → Bool} {d : ℕ}
    (hh : InputAgreement h s t f g d) (hs : #{x | f x = true} < 2 ^ d) : f = g := by
  by_contra hne
  apply hs.not_ge
  refine (hh.excess_lower h s t hne).trans (card_le_card ?_)
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩

end QGCT.Langlands.Arithmetic
