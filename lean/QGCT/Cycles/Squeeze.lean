module

public import QGCT.Cycles.Delete

/-!
# Deleting a matching coordinate without increasing the correction rank

If the old matrix has blocks a,b,c,D at the deleted coordinate, either
D or D+cb is invertible. In either case the correction factors through
the old correction. This works over all fields, including two elements.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Trim

variable {I J L K : Type*}

variable [Fintype I] [DecidableEq I] [Field K]
  {A : Matrix (Option I) (Option I) K} {B : Matrix I I K}

def adjoin (s : K) (u : I → K) : Option I → K
  | none => s
  | some i => u i

def core (A : Matrix (Option I) (Option I) K) := A.submatrix some some

def column (A : Matrix (Option I) (Option I) K) (i : I) := A (some i) none

def top (A : Matrix (Option I) (Option I) K) (u : I → K) :=
  ∑ j, A none (some j)*u j

def squeeze (A : Matrix (Option I) (Option I) K) (d : K) : Matrix I I K :=
  Matrix.of fun i j => A (some i) (some j) + d*A (some i) none*A none (some j)

omit [DecidableEq I] in
theorem tail_mul (A : Matrix (Option I) (Option I) K) (z : Option I → K) (i : I) :
    (A *ᵥ z) (some i)=column A i*z none+(core A *ᵥ Contract.tail z) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,column,core,Contract.tail]

omit [DecidableEq I] in
theorem squeeze_mul (A : Matrix (Option I) (Option I) K) (u : I → K) (i : I) :
    (squeeze A 1 *ᵥ u) i=(core A *ᵥ u) i + column A i*top A u := by
  simp [Matrix.mulVec,dotProduct,squeeze,core,column,top,add_mul,sum_add_distrib,
    mul_assoc,Finset.mul_sum]

theorem core_unit (ha : IsUnit A) (hc : ∃ u, core A *ᵥ u=column A) :
    IsUnit (core A) := by
  obtain ⟨u,hu⟩ := hc
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ha (adjoin 0 y)
  refine ⟨Contract.tail z + z none • u,?_⟩
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,hu]
  funext i
  have he := congrFun hz (some i)
  rw [tail_mul] at he
  change _ + z none * column A i = _
  rw [mul_comm,add_comm]
  exact he

theorem corrected_unit (ha : IsUnit A) (hc : ¬ ∃ u, core A *ᵥ u=column A) :
    IsUnit (squeeze A 1) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (squeeze A 1).mulVecLin
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have he (i : I) : (core A *ᵥ u) i + column A i*top A u=0 := by
    rw [← squeeze_mul]
    exact congrFun hu i
  have ht : top A u=0 := by
    by_contra hn
    apply hc
    refine ⟨(-(top A u)⁻¹) • u,?_⟩
    rw [Matrix.mulVec_smul]
    funext i
    change -(top A u)⁻¹*(core A *ᵥ u) i=_
    rw [eq_neg_of_add_eq_zero_left (he i),neg_mul_neg,mul_comm (column A i),
      inv_mul_cancel_left₀ hn]
  have hz : adjoin 0 u=0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr ha
    rw [Matrix.mulVec_zero]
    funext i
    cases i with
    | none => simpa [Matrix.mulVec,dotProduct,Fintype.sum_option,adjoin,top] using ht
    | some i =>
      rw [tail_mul]
      change column A i*0+(core A *ᵥ u) i=0
      simpa [ht] using he i
  exact funext fun i => congrFun hz (some i)

theorem squeeze_unit (ha : IsUnit A) : ∃ d, IsUnit (squeeze A d) := by
  by_cases hc : ∃ u, core A *ᵥ u=column A
  · have he : squeeze A 0=core A := by ext;simp [squeeze,core]
    exact ⟨0,he.symm ▸ core_unit ha hc⟩
  exact ⟨1,corrected_unit ha hc⟩

def combine (A : Matrix (Option I) (Option I) K) (d : K) : Matrix I (Option I) K :=
  Matrix.of fun i j => match j with
    | none => d*A (some i) none
    | some t => if i=t then 1 else 0

theorem squeeze_factor (A : Matrix (Option I) (Option I) K) (d : K) :
    squeeze A d-1=combine A d*(A-1).submatrix id some := by
  ext i j
  simp [squeeze,combine,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_option,ite_mul]
  ring

theorem squeeze_rank (A : Matrix (Option I) (Option I) K) (d : K) :
    (squeeze A d-1).rank ≤ (A-1).rank := by
  rw [squeeze_factor]
  exact (Matrix.rank_mul_le_right _ _).trans
    (Matrix.rank_submatrix_le_of_finite_width _ _ _)

def extend (B : Matrix I I K) : Matrix (Option I) (Option I) K :=
  Matrix.of fun x y => match x,y with
    | none,none => 1
    | some i,some j => B i j
    | _,_ => 0

theorem extend_unit (hb : IsUnit B) : IsUnit (extend B) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro z
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hb (Contract.tail z)
  refine ⟨adjoin (z none) u,?_⟩
  funext i
  cases i with
  | none => simp [Matrix.mulVec,dotProduct,Fintype.sum_option,extend,adjoin]
  | some i =>
    rw [tail_mul]
    change 0*z none+(B *ᵥ u) i=_
    rw [hu,zero_mul,zero_add]
    rfl

def includeRows (I K : Type*) [DecidableEq I] [Field K] : Matrix (Option I) I K :=
  Matrix.of fun x j => if x=some j then 1 else 0

theorem extend_factor (B : Matrix I I K) :
    extend B-1=includeRows I K*(B-1)*(includeRows I K).transpose := by
  ext (_|i) (_|j) <;> simp [Matrix.mul_apply,Matrix.one_apply,includeRows,extend,ite_mul,mul_ite]

theorem extend_rank (B : Matrix I I K) : (extend B-1).rank ≤ (B-1).rank := by
  rw [extend_factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Trim

end Switching

end QGCT.Cycles
