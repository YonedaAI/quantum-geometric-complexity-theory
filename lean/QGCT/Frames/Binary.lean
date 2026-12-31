module

public import QGCT.Frames.Pair

/-!
# Separating a single index bit from the even Walsh basis
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Frames

open Cslib QGCT.Walsh QGCT.Factorization Matrix
open scoped RealInnerProductSpace

variable {d r m n : ℕ} {ι : Type} [Fintype ι] {a B : ℝ}

open Cslib.BitString (signVal signVal_xor)

def extend (b : Bool) (x : BitString d) : BitString (d+1) :=
  Fin.cons b x

def coordinates (d : ℕ) : (Bool × BitString d) ≃ BitString (d+1) :=
  Fin.consEquiv (fun _ => Bool)

theorem binary_sum (f : BitString (d+1) → ℝ) :
    ∑ x, f x = ∑ b, ∑ y, f (extend b y) := by
  rw [← (coordinates d).sum_comp, Fintype.sum_prod_type]
  rfl

theorem extend_kernel (s t : Bool) (x y : BitString d) :
    kernel false (extend s x) (extend t y) =
      signVal (s*t) * kernel false x y := by
  simp only [kernel, dotProduct, Fin.sum_univ_succ, extend, Fin.cons_zero, Fin.cons_succ,
    Bool.false_xor, Bool.add_eq_xor, signVal_xor]

def rotate (w : Bool → ℝ) (s : Bool) := ∑ t, signVal (s*t) * w t

theorem rotate_apply (w : Bool → ℝ) (s : Bool) :
    rotate w s = w false + (if s then -w true else w true) := by
  cases s <;> simp [rotate, Bool.mul_eq_and, signVal] <;> ring

theorem size_root (d : ℕ) :
    Real.sqrt ((2:ℝ)^(d+d+1)) = Real.sqrt 2 * 2^d := by
  rw [pow_succ, pow_add, mul_comm, Real.sqrt_mul (by norm_num), Real.sqrt_mul_self (by positivity)]

def top (j : BitString (d+d)) (w : Bool → ℝ) (x : BitString (d+d+1)) :=
  rotate w (x 0) * left j (Fin.tail x)

def bottom (j : BitString (d+d)) (w : Bool → ℝ) (y : BitString (d+d+1)) :=
  Real.sqrt 2 * w (y 0) * right j (Fin.tail y)

theorem intertwine (j : BitString (d+d)) (w : Bool → ℝ) (x : BitString (d+d+1)) :
    ∑ y, kernel false x y * bottom j w y =
      Real.sqrt ((2:ℝ)^(d+d+1)) * top j w x := by
  obtain ⟨⟨s,u⟩,rfl⟩ := (coordinates (d+d)).surjective x
  change (∑ y, kernel false (extend s u) y * bottom j w y) =
    Real.sqrt ((2:ℝ)^(d+d+1)) * top j w (extend s u)
  have ht (t) : ∑ y, kernel false (extend s u) (extend t y) * bottom j w (extend t y) =
      signVal (s*t) * (Real.sqrt 2 * w t) * ((2:ℝ)^d * left j u) := by
    rw [← relation, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [extend_kernel]
    simp only [bottom, extend, Fin.cons_zero, Fin.tail_cons]
    ring
  rw [binary_sum]
  simp only [ht]
  simp only [top, extend, Fin.cons_zero, Fin.tail_cons, size_root, rotate, sum_mul, mul_sum]
  exact sum_congr rfl fun t _ => by ring
end QGCT.Frames
