module

public import QGCT.Holography.Lift
public import QGCT.TensorPricing.GraphPower

/-!
# Boundary, logical and erased indices of a tripartite tensor
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Holography

open Matrix
open scoped ComplexConjugate
variable {I A E : Type*} [Fintype I] [DecidableEq I] [Fintype A]
variable {V : E → Matrix A I ℂ} {X Y : Matrix I I ℂ}

open scoped Kronecker
open QGCT.TensorPricing

/-- Rows are the accessible region. Columns pair the erased region with
the logical input. This particular flattening defines the cut. -/
def cut (V : E → Matrix A I ℂ) : Matrix A (E × I) ℂ :=
  Matrix.of fun a u => V u.1 a u.2

def block (X : Matrix I I ℂ) [DecidableEq E] : Matrix (E × I) (E × I) ℂ :=
  Matrix.of fun u v => if u.1 = v.1 then X u.2 v.2 else 0

variable [Fintype E] [DecidableEq E]

omit [DecidableEq I] [Fintype A] in
theorem block_right {D : Type*} (T : Matrix D (E × I) ℂ) (X : Matrix I I ℂ) (a : D)
    (e : E) (i : I) : (T * block (E:=E) X) a (e,i) = ∑ j, T a (e,j) * X j i := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,block,mul_ite]

omit [DecidableEq I] [Fintype A] in
theorem block_left {D : Type*} (T : Matrix (E × I) D ℂ) (X : Matrix I I ℂ) (a : D)
    (e : E) (i : I) : (block (E:=E) X * T) (e,i) a = ∑ j, X i j * T (e,j) a := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,block,ite_mul]

omit [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype I] in
theorem gram_entry (V : E → Matrix A I ℂ) (e f : E) (i j : I) :
    ((cut V)ᴴ * cut V) (e,i) (f,j) = ((V e)ᴴ * V f) i j := rfl

/-- The erased region records all logical matrix coefficients of these pairings. -/
def Invisible (V : E → Matrix A I ℂ) (X : Matrix I I ℂ) :=
  ∀ e f, (V e)ᴴ * V f * X = X * ((V e)ᴴ * V f)

omit [DecidableEq I] in
theorem invisible_iff :
    Invisible V X ↔ (cut V)ᴴ * cut V * block (E:=E) X = block (E:=E) X * ((cut V)ᴴ * cut V) := by
  constructor
  · intro h
    ext ⟨e,i⟩ ⟨f,j⟩
    rw [block_left,block_right]
    exact congrArg (fun M : Matrix I I ℂ => M i j) (h e f)
  intro h e f
  ext i j
  have he := congrArg (fun M : Matrix (E × I) (E × I) ℂ => M (e,i) (f,j)) h
  simp only [block_right,block_left] at he
  exact he

/-- A single boundary representative must intertwine the operation and
its adjoint. Taking adjoints gives the second equality below. -/
def Recovers (V : E → Matrix A I ℂ) (X : Matrix I I ℂ) :=
  ∃ B : Matrix A A ℂ, ∀ e, B * V e = V e * X ∧ (V e)ᴴ * B = X * (V e)ᴴ

theorem recovery_iff : Recovers V X ↔ Invisible V X := by
  rw [invisible_iff,←extend_iff]
  apply exists_congr
  intro B
  constructor
  · intro h
    constructor
    · ext a ⟨e,i⟩
      rw [block_right]
      exact congrArg (fun M : Matrix A I ℂ => M a i) (h e).1
    ext ⟨e,i⟩ a
    rw [block_left]
    exact congrArg (fun M : Matrix I A ℂ => M i a) (h e).2
  rintro ⟨hl,hr⟩ e
  constructor
  · ext a i
    have := congrArg (fun M : Matrix A (E × I) ℂ => M a (e,i)) hl
    simp only [block_right] at this
    exact this
  ext i a
  have := congrArg (fun M : Matrix (E × I) A ℂ => M (e,i) a) hr
  simp only [block_left] at this
  exact this
end QGCT.Holography
