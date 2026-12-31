module

public import QGCT.Cycles.SatOrientationOperator

/-!
# Equality of full row spaces and stability under arbitrary right factors
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open Anchor (incidence)
variable {K : Type*} [Field K] {I J L : Type*} [Fintype I] [DecidableEq I]
    {M N : Matrix I J K}

def Orbit (M N : Matrix I J K) :=
  ∃ U : Matrix I I K, U * U = 1 ∧ U * M = N

theorem Orbit.unit (h : Orbit M N) :
    ∃ U : Matrix.GeneralLinearGroup I K, U.val * M = N ∧ U.val * U.val = 1 := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨⟨U,U,hu,hu⟩,he,hu⟩

theorem Orbit.symm (h : Orbit M N) : Orbit N M := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨U,hu,by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]⟩

theorem Orbit.post [Fintype J] (h : Orbit M N) (E : Matrix J L K) :
    Orbit (M * E) (N * E) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨U,hu,(Matrix.mul_assoc ..).symm⟩

theorem Orbit.span_le (h : Orbit M N) :
    Submodule.span K (Set.range N.row) ≤ Submodule.span K (Set.range M.row) := by
  obtain ⟨U,_,rfl⟩ := h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have he : (U * M).row i = ∑ j, U i j • M.row j := by
    funext k
    simp only [Matrix.row_apply,Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

theorem Orbit.span (h : Orbit M N) :
    Submodule.span K (Set.range M.row) = Submodule.span K (Set.range N.row) :=
  le_antisymm h.symm.span_le h.span_le

theorem Orbit.rank [Finite J] (h : Orbit M N) : M.rank = N.rank := by
  rw [← Matrix.finrank_span_range_row,← Matrix.finrank_span_range_row,h.span]

theorem Orbit.vanish [Fintype J] (h : Orbit M N) (E : Matrix J L K) :
    M * E = 0 ↔ N * E = 0 := by
  have aux {A B : Matrix I L K} (g : Orbit A B) (he : A = 0) : B = 0 := by
    obtain ⟨U,_,rfl⟩ := g
    rw [he,Matrix.mul_zero]
  exact ⟨aux (h.post E),aux (h.symm.post E)⟩

theorem Orbit.scale (h : Orbit M N) (a : K) : Orbit (a • M) (a • N) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨U,hu,Matrix.mul_smul ..⟩

theorem Orbit.change_basis [Fintype L] [DecidableEq L] (h : Orbit M N)
    {P : Matrix L I K} {Q : Matrix I L K} (hp : P * Q = 1) (hq : Q * P = 1) :
    Orbit (P * M) (P * N) := by
  obtain ⟨U,hu,rfl⟩ := h
  refine ⟨P * U * Q,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,← Matrix.mul_assoc Q,hq,Matrix.one_mul,
      ← Matrix.mul_assoc,Matrix.mul_assoc P,hu,Matrix.mul_one,hp]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hq,Matrix.one_mul,Matrix.mul_assoc]

theorem incidence_orbit (K : Type*) [Field K] (hR : Legal R) {b : ℕ} (hb : 100 ≤ b) (n : ℕ) :
    Orbit (incidence K sat n) (incidence K (preserve hR b) n) := by
  obtain ⟨u,v,h⟩ := involution K hR hb n
  exact ⟨_,h⟩

theorem incidence_rank (K : Type*) [Field K] (hR : Legal R) {b : ℕ} (hb : 100 ≤ b) (n : ℕ) :
    (incidence K sat n).rank = (incidence K (preserve hR b) n).rank :=
  (incidence_orbit K hR hb n).rank

end Orientation

end PrefixGeometry

end QGCT.Cycles
