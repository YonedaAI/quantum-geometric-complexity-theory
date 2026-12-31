module

public import QGCT.Quadrature.Rows

/-!
# The ordered suffix sums span all subset functions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

theorem zero_of_samples {W : Finset I} (hW : W.Nonempty) {m : Finset I → ℂ}
    (h : Samples W m) {A : Finset I} (hA : A ⊆ W) : m A = 0 := by
  have e := h [] (by simp) (by simp)
  simp only [expression, tails, zero_add, List.toFinset_nil, sdiff_empty] at e
  have he (i : I) (hi : i ∈ W) : m (insert i ∅) = m W :=
    constant_above W m h (insert_subset hi (empty_subset _))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at e
  rw [constant_above W m h hA]
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (card_pos.mpr hW).ne')

theorem expression_sub (W : Finset I) (L : List I) (m p : Finset I → ℂ) :
    expression W (fun A => m A - p A) L = expression W m L - expression W p L := by
  have he : tails (fun A => m A - p A) L = tails m L - tails p L := by
    induction L with
    | nil => simp [tails]
    | cons i L ih => rw [tails,tails,tails,ih]; ring
  simp only [expression, he, sum_sub_distrib]
  ring

theorem expression_sum (W : Finset I) (L : List I) (P : Finset (Finset I))
    (c : Finset I → ℂ) (m : Finset I → Finset I → ℂ) :
    expression W (fun A => ∑ S ∈ P, c S * m S A) L =
      ∑ S ∈ P, c S * expression W (m S) L := by
  have he : tails (fun A => ∑ S ∈ P, c S * m S A) L =
      ∑ S ∈ P, c S * tails (m S) L := by
    induction L with
    | nil => simp [tails]
    | cons i L ih => simp only [tails, ih, mul_add, sum_add_distrib]
  simp only [expression, he, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm (s := W \ L.toFinset)]

/-- Multiplicity of the trivial character. -/
def unitMass (A : Finset I) : ℂ := if A = ∅ then 1 else 0

theorem exact (W : Finset I) (L : List I) :
    expression W unitMass L = if L = [] then 0 else 1 := by
  have e : tails (unitMass (I := I)) L = if L = [] then 0 else 1 := by
    induction L with
    | nil => simp [tails]
    | cons i L ih =>
      rw [tails,ih]
      cases L <;> simp [unitMass]
  simp [expression,e,unitMass]
end QGCT.Quadrature
