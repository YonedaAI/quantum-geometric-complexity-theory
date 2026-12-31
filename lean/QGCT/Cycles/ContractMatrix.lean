module

public import QGCT.Cycles.TrackRank

/-!
# Removing one forced transition preserves all fixed-vector dimensions

The new row is indexed by none. Its input is forced to the old row t
with multiplier c, and its output is the old t-th row divided by c.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Contract

variable {I J L K : Type*}

variable [Field K] [Fintype I] [DecidableEq I] {c : K} {t : I} {B : Matrix I I K}

def insertStep (t : I) (c : K) (B : Matrix I I K) : Matrix (Option I) (Option I) K :=
  Matrix.of fun x y =>
    match x,y with
    | none,none => 0
    | none,some j => c⁻¹ * B t j
    | some i,none => if i=t then c else 0
    | some i,some j => if i=t then 0 else B i j

def tail (x : Option I → K) (i : I) := x (some i)

def attach (t : I) (c : K) (x : I → K) : Option I → K
  | none => c⁻¹ * x t
  | some i => x i

theorem step_none (t : I) (c : K) (B : Matrix I I K) (x : Option I → K) :
    (insertStep t c B *ᵥ x) none = c⁻¹ * (B *ᵥ tail x) t := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,insertStep,tail,Finset.mul_sum,mul_assoc]

theorem step_at (t : I) (c : K) (B : Matrix I I K) (x : Option I → K) :
    (insertStep t c B *ᵥ x) (some t) = c*x none := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,insertStep]

theorem step_other {i : I} (hi : i≠t) (c : K) (B : Matrix I I K) (x : Option I → K) :
    (insertStep t c B *ᵥ x) (some i) = (B *ᵥ tail x) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_option,insertStep,tail,hi]

theorem step_eq (hc : c≠0) (x y : Option I → K) :
    insertStep t c B *ᵥ x = insertStep t c B *ᵥ y ↔
      x none=y none ∧ B *ᵥ tail x=B *ᵥ tail y := by
  constructor
  · intro h
    have he := congrFun h (some t)
    rw [step_at,step_at] at he
    refine ⟨mul_left_cancel₀ hc he,funext fun i => ?_⟩
    by_cases hi : i=t
    · subst i
      have hn := congrFun h none
      rw [step_none,step_none] at hn
      exact mul_left_cancel₀ (inv_ne_zero hc) hn
    simpa only [step_other hi] using congrFun h (some i)
  rintro ⟨h,h'⟩
  funext i
  cases i with
  | none => rw [step_none,step_none,h']
  | some i =>
    by_cases hi : i=t
    · rw [hi,step_at,step_at,h]
    rw [step_other hi,step_other hi,h']

theorem step_unit (hc : c≠0) :
    IsUnit (insertStep t c B) ↔ IsUnit B := by
  rw [← Matrix.mulVec_injective_iff_isUnit,← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro h x y he
    let f (z : I → K) : Option I → K := (Option.elim · 0 z)
    exact congrArg tail (h ((step_eq (B:=B) (t:=t) hc (f x) (f y)).mpr ⟨rfl,he⟩))
  intro h x y he
  obtain ⟨hn,ht⟩ := (step_eq hc x y).mp he
  funext i
  cases i with
  | none => exact hn
  | some i => exact congrFun (h ht) i

theorem step_fixed (hc : c≠0) (x : Option I → K) :
    x∈(insertStep t c B-1).mulVecLin.ker ↔
      x none=c⁻¹*x (some t) ∧ tail x∈(B-1).mulVecLin.ker := by
  simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.sub_mulVec,Matrix.one_mulVec,
    sub_eq_zero]
  constructor
  · intro h
    have ht := congrFun h (some t)
    rw [step_at] at ht
    refine ⟨by rw [← ht,inv_mul_cancel_left₀ hc],funext fun i => ?_⟩
    by_cases hi : i=t
    · subst i
      have he := congrFun h none
      rw [step_none] at he
      exact (mul_inv_cancel_left₀ hc _).symm.trans ((congrArg (c*·) he).trans ht)
    exact (step_other hi c B x).symm.trans (congrFun h (some i))
  rintro ⟨hn,ht⟩
  funext i
  cases i with
  | none => rw [step_none,ht,hn];rfl
  | some i =>
    by_cases hi : i=t
    · rw [hi,step_at,hn,mul_inv_cancel_left₀ hc]
    rw [step_other hi,ht]
    rfl

def fixedEquiv (hc : c≠0) :
    (insertStep t c B-1).mulVecLin.ker ≃ₗ[K] (B-1).mulVecLin.ker where
  toFun x := ⟨tail x.val,((step_fixed hc _).mp x.property).2⟩
  invFun x := ⟨attach t c x.val,(step_fixed hc _).mpr ⟨rfl,x.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none => exact ((step_fixed hc _).mp x.property).1.symm
    | some i => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem step_rank (hc : c≠0) (t : I) (B : Matrix I I K) :
    (insertStep t c B-1).rank=(B-1).rank+1 := by
  have h := (insertStep t c B-1).mulVecLin.finrank_range_add_finrank_ker
  have h' := (B-1).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,(fixedEquiv (B:=B) (t:=t) hc).finrank_eq,
    Module.finrank_pi,Fintype.card_option] at h
  rw [Matrix.finrank_range_mulVecLin,Module.finrank_pi] at h'
  omega

end Contract

end Switching

end QGCT.Cycles
