module

public import QGCT.Masking.QueryWalsh

/-!
# One-flag realization of a bounded Walsh multiplier

For each address frequency w, reflect the flag along a two-dimensional
block with entries λ, √(1−λ²), √(1−λ²), −λ. The flag-false block of
the complete unitary implements the given real Walsh multiplier.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Coherent

variable {n : ℕ} {V : Type*} [Fintype V]

def spare (x : ℝ) : ℂ := Real.sqrt (1-x^2)

theorem spare_identity {x : ℝ} (hx : |x| ≤ 1) : (x:ℂ)^2 + spare x ^ 2 = 1 := by
  have h : 0 ≤ 1-x^2 := sub_nonneg.mpr (by simpa using
    (sq_le_sq.mpr (show |x| ≤ |(1:ℝ)| by simpa using hx)))
  unfold spare
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Real.sq_sqrt h]
  push_cast
  ring

@[simp] theorem spare_star (x : ℝ) : star (spare x) = spare x := by simp [spare]

abbrev Flagged (n : ℕ) (V : Type*) [Fintype V] := Space n (V × Bool)

def flagMap (V : Type*) [Fintype V] (r : BitString n → ℝ) : Module.End ℂ (Flagged n V) where
  toFun x := WithLp.toLp 2 fun i =>
    let a := i.1.1
    let v := i.1.2.1
    let b := i.1.2.2
    let c := i.2
    (if b then -(r a:ℂ) else (r a:ℂ)) * x ((a,(v,b)),c)
      + spare (r a) * x ((a,(v,!b)),c)
  map_add' x y := by
    apply PiLp.ext
    intro i
    simp [mul_add]
    ring
  map_smul' d x := by
    apply PiLp.ext
    rintro ⟨⟨a,v,b⟩,c⟩
    cases b <;> simp <;> ring

theorem flag_apply (r : BitString n → ℝ) (x : Flagged n V) (a : BitString n) (v : V)
    (b c : Bool) :
    flagMap V r x ((a,(v,b)),c) =
      (if b then -(r a:ℂ) else (r a:ℂ)) * x ((a,(v,b)),c)
        + spare (r a) * x ((a,(v,!b)),c) := rfl

theorem flag_involution (V : Type*) [Fintype V] (r : BitString n → ℝ)
    (hr : ∀ a, |r a| ≤ 1) : Function.Involutive (flagMap V r) := by
  intro x
  apply PiLp.ext
  rintro ⟨⟨a,v,b⟩,c⟩
  have hh := spare_identity (hr a)
  cases b <;> simp only [flag_apply,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
    ite_false]
  · linear_combination (norm := ring) x ((a,(v,false)),c) * hh
  · linear_combination (norm := ring) x ((a,(v,true)),c) * hh

theorem flag_symmetric (V : Type*) [Fintype V] (r : BitString n → ℝ) :
    (flagMap V r).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro v _
  simp [flag_apply,RCLike.inner_apply,spare]
  ring

def dilate (V : Type*) [Fintype V] (r : BitString n → ℝ) (hr : ∀ a, |r a| ≤ 1) :
    Flagged n V ≃ₗᵢ[ℂ] Flagged n V :=
  ((walsh n _).trans (reflection _ (flag_involution V r hr) (flag_symmetric V r))).trans
    (walsh n _)

theorem good_flag (r : BitString n → ℝ) (hr : ∀ a, |r a| ≤ 1)
    (x : Flagged n V) (hx : ∀ a v c, x ((a,(v,true)),c) = 0)
    (a : BitString n) (v : V) (c : Bool) :
    dilate V r hr x ((a,(v,false)),c) =
      scale n * ∑ w, wal a w * (r w * (walsh n _ x ((w,(v,false)),c))) := by
  change walsh n _ (flagMap V r (walsh n _ x)) ((a,(v,false)),c) = _
  simp [walsh_apply,flag_apply,hx]

end Coherent

end QGCT.Masking
