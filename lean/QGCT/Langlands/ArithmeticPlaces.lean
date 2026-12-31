module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Separable
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Closed points of the affine line over a finite field

A closed point of the affine line is a monic irreducible polynomial.
Its residue field has cardinality `q ^ degree`. The polynomial
`X ^ (q ^ n) - X` is squarefree and its irreducible factors are exactly
the points of degree dividing `n`. Thus the sum of these degrees is
`q ^ n`, the affine point count over the degree-`n` extension.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Polynomial Finset UniqueFactorizationMonoid
open scoped Classical

namespace QGCT.Langlands.Arithmetic

variable (k : Type*) [Field k]

/-- Finite places of the rational function field, represented without
a choice of associate. -/
abbrev Place := {P : k[X] // Irreducible P ∧ P.Monic}

variable {k}

def degree (P : Place k) : ℕ := P.val.natDegree

theorem degree_pos (P : Place k) : 0 < degree P :=
  P.property.1.natDegree_pos

/-- The residue algebra is the field obtained by adjoining a root. -/
theorem residue_card (P : Place k) : Nat.card (AdjoinRoot P.val) = Nat.card k ^ degree P := by
  have : Module.Finite k (AdjoinRoot P.val) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis P.property.1.ne_zero).basis
  rw [Module.natCard_eq_pow_finrank (K := k)]
  exact congrArg (fun n => Nat.card k ^ n) (finrank_quotient_span_eq_natDegree (f := P.val))

variable (k) [Fintype k]

/-- The roots are precisely the fixed points of the `n`-th power of
arithmetic Frobenius in an algebraic closure. -/
def fixedPolynomial (n : ℕ) : k[X] := X ^ (Nat.card k ^ n) - X

theorem fixedPolynomial_ne_zero {n : ℕ} (hn : 0 < n) : fixedPolynomial k n ≠ 0 :=
  X_pow_sub_X_ne_zero (Nat.one_lt_pow hn.ne' Finite.one_lt_card)

theorem fixedPolynomial_squarefree {n : ℕ} (hn : 0 < n) : Squarefree (fixedPolynomial k n) := by
  have he : derivative (fixedPolynomial k n) = -1 := by
    rw [fixedPolynomial, map_sub, derivative_X_pow, derivative_X, Nat.cast_pow,
      ← Fintype.card_eq_nat_card, Nat.cast_card_eq_zero, zero_pow hn.ne',
      map_zero, zero_mul, zero_sub]
  apply Polynomial.Separable.squarefree
  rw [Polynomial.Separable, he]
  exact ⟨0, -1, by simp⟩

/-- Closed points admitting a rational point over the degree-`n` extension. -/
def splitPlaces (n : ℕ) : Finset (Place k) :=
  (normalizedFactors (fixedPolynomial k n)).toFinset.subtype
    (fun f => Irreducible f ∧ f.Monic)

theorem mem_splitPlaces {n : ℕ} (hn : 0 < n) (P : Place k) :
    P ∈ splitPlaces k n ↔ degree P ∣ n := by
  simp only [splitPlaces, Finset.mem_subtype, Multiset.mem_toFinset,
    Polynomial.mem_normalizedFactors_iff (fixedPolynomial_ne_zero k hn),
    P.property.1, P.property.2, true_and]
  exact P.property.1.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.symm

/-- The affine-line point count, obtained by squarefree factorization. -/
theorem sum_degree_splitPlaces {n : ℕ} (hn : 0 < n) :
    ∑ P ∈ splitPlaces k n, degree P = Nat.card k ^ n := by
  let F := normalizedFactors (fixedPolynomial k n)
  have hF : F.Nodup := (squarefree_iff_nodup_normalizedFactors
    (fixedPolynomial_ne_zero k hn)).mp (fixedPolynomial_squarefree k hn)
  have hp : ∀ f ∈ F.toFinset, Irreducible f ∧ f.Monic := by
    intro f hf
    have h := (Polynomial.mem_normalizedFactors_iff (fixedPolynomial_ne_zero k hn)).mp
      (Multiset.mem_toFinset.mp hf)
    exact ⟨h.1,h.2.1⟩
  rw [splitPlaces, show degree (k := k) = (fun P => P.val.natDegree) from rfl,
    Finset.sum_subtype_eq_sum_filter Polynomial.natDegree, filter_true_of_mem hp]
  change (F.toFinset.val.map Polynomial.natDegree).sum = _
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hF, sum_natDegree_normalizedFactors,
    fixedPolynomial, natDegree_X_pow_sub_X (Nat.one_lt_pow hn.ne' Finite.one_lt_card)]

/-- All finite places through a given degree. -/
def placesThrough (N : ℕ) : Finset (Place k) :=
  (Icc 1 N).biUnion (splitPlaces k)

@[simp] theorem mem_placesThrough {N : ℕ} (P : Place k) :
    P ∈ placesThrough k N ↔ degree P ≤ N := by
  rw [placesThrough, mem_biUnion]
  constructor
  · rintro ⟨n,hn,hP⟩
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact (Nat.le_of_dvd h₁ ((mem_splitPlaces k h₁ P).mp hP)).trans h₂
  · intro hP
    exact ⟨degree P, mem_Icc.mpr ⟨degree_pos P,hP⟩,
      (mem_splitPlaces k (degree_pos P) P).mpr dvd_rfl⟩

/-- One may enlarge the finite Euler product arbitrarily after all
places of degree at most `n` have been included. -/
theorem sum_degree_dvd {n : ℕ} (hn : 0 < n) (S : Finset (Place k))
    (hS : placesThrough k n ⊆ S) :
    ∑ P ∈ S with degree P ∣ n, degree P = Nat.card k ^ n := by
  have he : S.filter (fun P => degree P ∣ n) = splitPlaces k n := by
    ext P
    rw [mem_filter, mem_splitPlaces k hn]
    exact ⟨And.right, fun h => ⟨hS ((mem_placesThrough k P).mpr (Nat.le_of_dvd hn h)), h⟩⟩
  rw [he, sum_degree_splitPlaces k hn]

end QGCT.Langlands.Arithmetic
