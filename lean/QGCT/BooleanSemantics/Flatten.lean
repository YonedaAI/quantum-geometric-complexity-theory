module

public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Idempotents
import Mathlib.Tactic.Ring

/-!
# Erasing Taylor coefficients of Boolean-valued polynomials

One AND of a wire with itself followed by one OR of the result with itself
gives `1 - (1 - z²)²`. This polynomial preserves Boolean values and squares
the ideal containing the idempotence defect. After `t` rounds, the expansion
at each Boolean point is constant through all degrees strictly below `2 ^ t`.

The argument uses the polynomial Taylor expansion, so it applies without
division and does not lose information to factorials in small characteristic.
-/

@[expose] public section

noncomputable section

namespace QGCT.BooleanSemantics

open MvPolynomial
open Cslib.BitString (bitPoint bitVal boolIdeal mem_boolIdeal_iff_forall_eval_bitPoint)

section Algebra

variable {A B : Type*} [CommRing A] [CommRing B]

/-- A two-gate polynomial which doubles the order of idempotence. -/
def flattenStep (z : A) : A := 1 - (1 - z ^ 2) ^ 2

/-- Iterate the two-gate operation `t` times. -/
def flatten : ℕ → A → A
  | 0, z => z
  | t + 1, z => flattenStep (flatten t z)

theorem flattenStep_defect (z : A) :
    flattenStep z ^ 2 - flattenStep z = -(2 - z ^ 2) * (1 + z) ^ 2 * (z ^ 2 - z) ^ 2 := by
  unfold flattenStep
  ring

theorem map_flatten {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (t : ℕ) (z : A) : φ (flatten t z) = flatten t (φ z) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [flatten, flattenStep, map_sub, map_one, map_pow, ih]

theorem flatten_fixed (t : ℕ) {z : A} (hz : IsIdempotentElem z) : flatten t z = z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [flatten, ih, flattenStep, sq z, hz.eq, sq, sub_mul, one_mul, mul_sub, mul_one, hz.eq,
      sub_self, sub_zero, sub_sub_cancel]

theorem flatten_defect_mem {I : Ideal A} {z : A} (hz : z ^ 2 - z ∈ I) (t : ℕ) :
    flatten t z ^ 2 - flatten t z ∈ I ^ (2 ^ t) := by
  induction t with
  | zero => simpa [flatten] using hz
  | succ t ih =>
    rw [flatten, flattenStep_defect, pow_succ (2 : ℕ), pow_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow ih 2)

theorem idempotent_mk_iff {I : Ideal A} {z : A} :
    IsIdempotentElem (Ideal.Quotient.mk I z) ↔ z ^ 2 - z ∈ I := by
  rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq, sq]

theorem flatten_sub_mem {I : Ideal A} {z : A} (hz : z ^ 2 - z ∈ I) (t : ℕ) :
    flatten t z - z ∈ I := by
  rw [← Ideal.Quotient.eq, map_flatten]
  exact flatten_fixed t (idempotent_mk_iff.mpr hz)

/-- Idempotents modulo `I ^ k` agreeing modulo `I` agree modulo `I ^ k`. -/
theorem idempotent_lift_unique {I : Ideal A} {k : ℕ} {x y : A}
    (hx : x ^ 2 - x ∈ I ^ k) (hy : y ^ 2 - y ∈ I ^ k) (hxy : x - y ∈ I) :
    x - y ∈ I ^ k := by
  apply Ideal.Quotient.eq.mp
  apply eq_of_isNilpotent_sub_of_isIdempotentElem
    (idempotent_mk_iff.mpr hx) (idempotent_mk_iff.mpr hy)
  exact ⟨k, by rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
               exact Ideal.pow_mem_pow hxy k⟩

/-- A lift agreeing with an actual idempotent at order one agrees with it to
order `2 ^ t` after `t` rounds. -/
theorem flatten_sub_mem_pow {I : Ideal A} {z e : A}
    (he : IsIdempotentElem e) (hz : z - e ∈ I) (t : ℕ) :
    flatten t z - e ∈ I ^ (2 ^ t) := by
  have hd : z ^ 2 - z ∈ I := by
    rw [← idempotent_mk_iff, Ideal.Quotient.eq.mpr hz]
    exact he.map _
  refine idempotent_lift_unique (flatten_defect_mem hd t) ?_ ?_
  · rw [sq, he.eq, sub_self]
    exact Ideal.zero_mem _
  · simpa only [sub_add_sub_cancel] using Ideal.add_mem I (flatten_sub_mem hd t) hz

end Algebra

variable {ι R : Type*} [CommRing R]

/-- A formal polynomial represents a Boolean function on the Boolean cube. -/
def Represents (p : MvPolynomial ι R) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, eval (bitPoint x) p = bitVal R (f x)

theorem bitVal_idempotent (R : Type*) [CommRing R] (b : Bool) : IsIdempotentElem (bitVal R b) := by
  cases b <;> simp [IsIdempotentElem]

variable {p : MvPolynomial ι R} {f : (ι → Bool) → Bool}

theorem Represents.defect (hp : Represents p f) : p ^ 2 - p ∈ boolIdeal ι R := by
  rw [mem_boolIdeal_iff_forall_eval_bitPoint]
  intro x
  rw [map_sub, map_pow, hp x, sq, (bitVal_idempotent _ _).eq, sub_self]

theorem Represents.flatten (hp : Represents p f) (t : ℕ) :
    Represents (QGCT.BooleanSemantics.flatten t p) f := by
  intro x
  rw [map_flatten, hp x, flatten_fixed _ (bitVal_idempotent _ _)]

/-- Around an arbitrary idempotent value, the translated polynomial is constant
modulo the indicated power of the ideal of variables. -/
theorem shift_flatten_sub_mem_pow (p : MvPolynomial ι R) (a : ι → R)
    (ha : IsIdempotentElem (eval a p)) (t : ℕ) :
    shift a (flatten t p) - C (eval a p) ∈ idealOfVars ι R ^ (2 ^ t) := by
  rw [map_flatten]
  apply flatten_sub_mem_pow (ha.map C)
  rw [← pow_one (idealOfVars ι R), mem_pow_idealOfVars_iff']
  intro m hm
  have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm))
  subst m
  rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_zero_shift]
  simp

/-- All positive Taylor coefficients below order `2 ^ t` vanish simultaneously
at all Boolean points. -/
theorem Represents.taylor_flatten (hp : Represents p f) (t : ℕ)
    (x : ι → Bool) (m : ι →₀ ℕ) (hm : 0 < m.degree) (hlt : m.degree < 2 ^ t) :
    (shift (bitPoint x : ι → R) (QGCT.BooleanSemantics.flatten t p)).coeff m = 0 := by
  classical
  have hi : IsIdempotentElem (eval (bitPoint x) p) := by
    rw [hp x]
    exact bitVal_idempotent _ _
  have h := (mem_pow_idealOfVars_iff' _ _).mp
    (shift_flatten_sub_mem_pow p (bitPoint x) hi t) m hlt
  have hne : m ≠ 0 := fun he => hm.ne ((Finsupp.degree_eq_zero_iff m).mpr he).symm
  rwa [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_C, ite_eq_right hne, sub_zero] at h

end QGCT.BooleanSemantics
