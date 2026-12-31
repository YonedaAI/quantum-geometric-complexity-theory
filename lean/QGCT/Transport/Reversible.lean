module

public import QGCT.Transport.Pencil
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.Abel

/-!
# Exact rank transfer from two linear intertwining systems to an isomorphism
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open Matrix
variable {I J K Ω : Type*} [Fintype I] [DecidableEq I] [Field K]

/-- Simultaneous intertwining for an arbitrary family. The family need
not itself be a group, and may contain singular operators. -/
def Intertwines (X Y : Ω → Matrix I I K) (A : Matrix I I K) : Prop :=
  ∀ i, A * X i = Y i * A

variable {X Y Z : Ω → Matrix I I K} {A B : Matrix I I K}

omit [DecidableEq I] in
lemma Intertwines.comp (h : Intertwines X Y A) (k : Intertwines Y Z B) :
    Intertwines X Z (B * A) := by
  intro i
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]

omit [DecidableEq I] in
lemma Intertwines.sub (h : Intertwines X Y A) (k : Intertwines X Y B) :
    Intertwines X Y (A - B) := by
  intro i
  rw [sub_mul, mul_sub, h, k]

omit [DecidableEq I] in
lemma Intertwines.smul (h : Intertwines X Y A) (t : K) :
    Intertwines X Y (t • A) := by
  intro i
  rw [smul_mul_assoc, mul_smul_comm, h]

lemma Intertwines.inv {U : GL I K} (h : Intertwines X Y U.val) :
    Intertwines Y X (U⁻¹).val := by
  intro i
  symm
  rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, h, mul_assoc, Units.mul_inv, mul_one]

lemma identity (X : Ω → Matrix I I K) : Intertwines X X 1 :=
  fun _ => by rw [one_mul,mul_one]

/-- The two defects use the SAME reference P. -/
def errors (P A B : Matrix I I K) : Matrix (I ⊕ I) I K :=
  Matrix.fromRows (A - P) (B * P - 1)

/-- One isomorphism and one left multiplier suffice for all pairs of
matrices of prescribed vectors, even if their number of columns varies. -/
theorem interpolate [Infinite K] {R : GL I K} (hR : Intertwines X Y R.val)
    (hA : Intertwines X Y A) (hB : Intertwines Y X B) :
    ∃ (U : GL I K) (T : Matrix I (I ⊕ I) K), Intertwines X Y U.val ∧
      ∀ {J : Type*} (S P : Matrix I J K),
        U.val * S - P = T * fromRows (A*S-P) (B*P-S) := by
  obtain ⟨t,L,M,hL,hM⟩ := regularize R A B
  have l : Intertwines X Y L.val := hL.symm ▸ (hR.smul t).sub hA
  have m : Intertwines Y Y M.val := hM.symm ▸ ((hB.comp hR).smul t).sub (identity Y)
  refine ⟨M⁻¹ * L, -(M⁻¹).val * fromCols 1 (t • R.val), l.comp m.inv, ?_⟩
  intro J S P
  have eq : fromCols 1 (t • R.val) * fromRows (A*S-P) (B*P-S) = M.val * P - L.val * S := by
    rw [fromCols_mul_fromRows, Matrix.one_mul, hM, hL, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc]
    abel
  rw [Matrix.mul_assoc, eq, Matrix.neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, neg_sub, Units.val_mul, Matrix.mul_assoc]

theorem factor [Infinite K] {R : GL I K} (hR : Intertwines X Y R.val)
    (hA : Intertwines X Y A) (hB : Intertwines Y X B) :
    ∃ (U : GL I K) (T : Matrix I (I ⊕ I) K), Intertwines X Y U.val ∧
      ∀ P : Matrix I I K, U.val - P = T * errors P A B := by
  obtain ⟨U,T,hu,ht⟩ := interpolate hR hA hB
  exact ⟨U,T,hu,fun P => by simpa only [Matrix.mul_one,errors] using ht 1 P⟩

theorem backward (P : Matrix I I K) (U : GL I K) :
    errors P U.val (U⁻¹).val = fromRows (1 : Matrix I I K) (-(U⁻¹).val) * (U.val - P) := by
  rw [errors, fromRows_mul, one_mul, neg_mul, mul_sub, Units.inv_mul, neg_sub]

/-- Inside a given isomorphism class the entire rank-threshold problem
is the intersection of an affine family with a determinantal variety. -/
theorem rank_iff [Infinite K] {R : GL I K} (hR : Intertwines X Y R.val)
    (P : Matrix I I K) (r : ℕ) :
    (∃ U : GL I K, Intertwines X Y U.val ∧ (U.val - P).rank ≤ r) ↔
    (∃ A B, Intertwines X Y A ∧ Intertwines Y X B ∧ (errors P A B).rank ≤ r) := by
  constructor
  · rintro ⟨U,h,hp⟩
    refine ⟨U.val,(U⁻¹).val,h,h.inv,?_⟩
    rw [backward]
    exact (rank_mul_le_right _ _).trans hp
  · rintro ⟨A,B,h,k,hp⟩
    obtain ⟨U,T,hU,eq⟩ := factor hR h k
    refine ⟨U,hU,?_⟩
    rw [eq]
    exact (rank_mul_le_right _ _).trans hp
end QGCT.Transport
