module

public import QGCT.Return.Grade

/-!
# One representative of a full-turn fixed vector at each time
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Return

open Matrix QGCT.GeometricComplexity QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber
open QGCT.Cycles QGCT.Cycles.Switching
open scoped Fin.CommRing
variable {I K X α : Type*} [Fintype I] [DecidableEq I] [Field K]
    {L : ℕ} [NeZero L] {t : I → Fin L} {A : Matrix I I K}

def Times (A : Matrix I I K) := LinearMap.ker (A-1).mulVecLin

theorem times_iff {x : I → K} : x ∈ Times A ↔ A *ᵥ x = x := by
  rw [Times,LinearMap.mem_ker,mulVecLin_apply,Matrix.sub_mulVec,one_mulVec,sub_eq_zero]

theorem iterate_fixed {x : I → K} (hx : x ∈ Times A) (j : ℕ) :
    A^j *ᵥ x = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',← mulVec_mulVec,ih,times_iff.mp hx]

def keep (t : I → Fin L) (a : Fin L) (x : I → K) (i : I) := if a=t i then x i else 0

theorem sliced (hg : Graded t A) (a : Fin L) (x : I → K) (j : ℕ) (i : I) :
    (A^j *ᵥ keep t a x) i =
      if a = t i + (j : Fin L) then (A^j *ᵥ x) i else 0 := by
  simp only [Matrix.mulVec,dotProduct,keep]
  split
  · rename_i ha
    apply sum_congr rfl
    intro y _
    by_cases hy : (A^j) i y = 0
    · simp [hy]
    simp [ha,lifted hg j i y hy]
  rename_i ha
  apply sum_eq_zero
  intro y _
  by_cases hy : (A^j) i y = 0
  · simp [hy]
  simp [lifted hg j i y hy,ha]

theorem preserved (hg : Graded t A) {x : I → K} (hx : x ∈ Times (A^L)) (a : Fin L) :
    keep t a x ∈ Times (A^L) := by
  rw [times_iff]
  funext i
  rw [sliced hg,Fin.natCast_eq_zero.mpr (dvd_refl _),add_zero,times_iff.mp hx]
  rfl

def spreadAt (t : I → Fin L) (A : Matrix I I K) (a : Fin L) (x : I → K) :=
  (∑ r ∈ range L, A^r) *ᵥ keep t a x

theorem spread_fixed (hg : Graded t A) {x : I → K}
    (hx : x ∈ Times (A^L)) (a : Fin L) : spreadAt t A a x ∈ Times A := by
  rw [Times,LinearMap.mem_ker,mulVecLin_apply,spreadAt,mulVec_mulVec,mul_geom_sum]
  exact LinearMap.mem_ker.mp (preserved hg hx a)
end QGCT.Return
