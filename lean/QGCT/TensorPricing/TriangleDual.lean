module

public import QGCT.TensorPricing.TriangleTests
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Simultaneous row and column obstruction

Fix `x, y` over a field extension, with `x E y = 0` for every element
`E` of the first terminal kernel. Consider ground-field matrices `D`
for which `D y` belongs to the span of the columns `E y` and `x D`
belongs to the span of the rows `x E`. The two conditions are imposed
simultaneously. The codimension of this space is at most the opposite
bond dimension.

Taking `x = 0` and `y` a generic column gives a necessary condition over
the rational function field without any assumption on field cardinality.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Module

namespace QGCT.TensorPricing.Triangle

variable {K P S Q I F J : Type*} [Field K] [Field F] [Fintype P] [Fintype S]

section Duality

omit [Fintype S] in
private theorem dot_span_iff (v : P → F) (E : J → P → F) :
    (∀ x, (∀ j, x ⬝ᵥ E j = 0) → x ⬝ᵥ v = 0) ↔
      v ∈ Submodule.span F (Set.range E) := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨f, hfv, hf⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨x, rfl⟩ := (dotProductEquiv F P).surjective f
    exact hfv (h x fun j => hf (Submodule.subset_span ⟨j, rfl⟩))
  · intro h x hx
    have he : Submodule.span F (Set.range E) ≤ LinearMap.ker (dotProductEquiv F P x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hx j
    exact he h

/-- Reshape the ground-field input and extend the coefficients. -/
def inputMatrix (φ : K →+* F) (d : P × S → K) : Matrix P S F :=
  Matrix.of fun p s => φ (d (p,s))

theorem probe_column (φ : K →+* F) (d : P × S → K) (x : P → F) (y : S → F) :
    probe φ x y d = x ⬝ᵥ inputMatrix φ d *ᵥ y := by
  simp [inputMatrix, probe, Matrix.mulVec, dotProduct, Finset.mul_sum]

theorem probe_row (φ : K →+* F) (d : P × S → K) (x : P → F) (y : S → F) :
    probe φ x y d = y ⬝ᵥ (x ᵥ* inputMatrix φ d) := by
  rw [probe_column, Matrix.dotProduct_mulVec, dotProduct_comm]

variable (A : Matrix I (P × S) K) (φ : K →+* F) (x : P → F) (y : S → F)

/-- Either vary the row while keeping `y`, or the column while keeping `x`. -/
abbrev DualTests :=
  {u : P → F // KillsKernel A φ u y} ⊕ {v : S → F // KillsKernel A φ x v}

def dualRows : DualTests A φ x y → P → F :=
  Sum.elim Subtype.val (fun _ => x)

def dualCols : DualTests A φ x y → S → F :=
  Sum.elim (fun _ => y) Subtype.val

def dualGrade : DualTests A φ x y → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

theorem dualTests_ordered (hxy : KillsKernel A φ x y) (a b : DualTests A φ x y)
    (hw : dualGrade A φ x y b ≤ dualGrade A φ x y a) :
    KillsKernel A φ (dualRows A φ x y a) (dualCols A φ x y b) := by
  rcases a with a | a <;> rcases b with b | b
  · exact a.property
  · exact (Nat.not_succ_le_zero 0 hw).elim
  · exact hxy
  · exact b.property

/-- Ground-field inputs invisible to both families of tests. -/
def dualUndetected : Submodule K (P × S → K) :=
  undetected φ (dualRows A φ x y) (dualCols A φ x y)

theorem mem_dualUndetected_iff (d : P × S → K) :
    d ∈ dualUndetected A φ x y ↔
      inputMatrix φ d *ᵥ y ∈ Submodule.span F
        (Set.range fun e : LinearMap.ker A.mulVecLin => inputMatrix φ e.val *ᵥ y) ∧
      x ᵥ* inputMatrix φ d ∈ Submodule.span F
        (Set.range fun e : LinearMap.ker A.mulVecLin => x ᵥ* inputMatrix φ e.val) := by
  rw [← dot_span_iff, ← dot_span_iff]
  constructor
  · intro hd
    constructor
    · intro u hu
      have hm : KillsKernel A φ u y := by
        intro e he
        rw [probe_column]
        exact hu ⟨e, he⟩
      rw [← probe_column]
      exact hd (.inl ⟨u, hm⟩)
    · intro v hv
      have hm : KillsKernel A φ x v := by
        intro e he
        rw [probe_row]
        exact hv ⟨e, he⟩
      rw [← probe_row]
      exact hd (.inr ⟨v, hm⟩)
  · rintro ⟨hcol, hrow⟩ (u | v)
    · change probe φ u.val y d = 0
      rw [probe_column]
      exact hcol u.val (fun e => by rw [← probe_column]; exact u.property _ e.property)
    · change probe φ x v.val d = 0
      rw [probe_row]
      exact hrow v.val (fun e => by rw [← probe_row]; exact v.property _ e.property)

end Duality

variable [Fintype Q] [Fintype I] [DecidableEq I]
    {A : Matrix I (P × S) K} {B : Matrix I (P × Q) K} {C : Matrix I (S × Q) K}

/-- Both membership conditions contribute to a single dimension obstruction. -/
theorem Extracts.dual_bound (h : Extracts A B C) (φ : K →+* F) (x : P → F) (y : S → F)
    (hxy : KillsKernel A φ x y) :
    Fintype.card I ≤ Fintype.card Q +
      finrank K ((dualUndetected A φ x y).map A.mulVecLin) :=
  h.ordered_test_bound φ _ _ _ (dualTests_ordered A φ x y hxy)

theorem Extracts.dual_codimension (h : Extracts A B C) (φ : K →+* F) (x : P → F) (y : S → F)
    (hxy : KillsKernel A φ x y) :
    Fintype.card P * Fintype.card S ≤ Fintype.card Q +
      finrank K (dualUndetected A φ x y) :=
  h.ordered_test_codimension φ _ _ _ (dualTests_ordered A φ x y hxy)


/-- Rational functions in the coordinates of the generic column. -/
abbrev ColumnField (S K : Type*) [Field K] := FractionRing (MvPolynomial S K)

noncomputable def columnInclusion (S K : Type*) [Field K] : K →+* ColumnField S K :=
  (algebraMap (MvPolynomial S K) (ColumnField S K)).comp MvPolynomial.C

noncomputable def genericColumn (S K : Type*) [Field K] : S → ColumnField S K :=
  fun s => algebraMap (MvPolynomial S K) (ColumnField S K) (MvPolynomial.X s)

/-- The space of ground-field matrices indistinguishable from the terminal
kernel after applying the generic column. -/
noncomputable def genericUndetected (A : Matrix I (P × S) K) : Submodule K (P × S → K) :=
  dualUndetected A (columnInclusion S K) 0 (genericColumn S K)

omit [Fintype I] [DecidableEq I] in
theorem mem_genericUndetected_iff (A : Matrix I (P × S) K) (d : P × S → K) :
    d ∈ genericUndetected A ↔
      inputMatrix (columnInclusion S K) d *ᵥ genericColumn S K ∈
        Submodule.span (ColumnField S K) (Set.range fun e : LinearMap.ker A.mulVecLin =>
          inputMatrix (columnInclusion S K) e.val *ᵥ genericColumn S K) := by
  rw [genericUndetected, mem_dualUndetected_iff]
  simp

/-- Quantitative generic-column obstruction modulo the actual kernel. -/
theorem Extracts.generic_column_bound (h : Extracts A B C) :
    Fintype.card I ≤ Fintype.card Q +
      finrank K ((genericUndetected A).map A.mulVecLin) :=
  h.dual_bound (columnInclusion S K) 0 (genericColumn S K) (by
    intro d _
    simp [probe])

theorem Extracts.generic_column_codimension (h : Extracts A B C) :
    Fintype.card P * Fintype.card S ≤ Fintype.card Q +
      finrank K (genericUndetected A) :=
  h.dual_codimension (columnInclusion S K) 0 (genericColumn S K) (by
    intro d _
    simp [probe])

/-- Exact recovery of the kernel by a generic column forbids a smaller
opposite bond regardless of the dimension of the kernel. -/
theorem Extracts.bound_of_generic_kernel (h : Extracts A B C)
    (he : genericUndetected A = LinearMap.ker A.mulVecLin) :
    Fintype.card I ≤ Fintype.card Q := by
  have hb := h.generic_column_codimension
  rw [he] at hb
  have ha := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, h.rank_left, Module.finrank_pi, Fintype.card_prod] at ha
  omega

end QGCT.TensorPricing.Triangle
