module

public import QGCT.Agreement.Pairs
public import Mathlib.Analysis.Real.Sqrt

/-!
# The second moment with arbitrary repetitions and real masses
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Agreement

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Masking QGCT.Masking.Rigidity QGCT.Masking.Coherent
open QGCT.Moments QGCT.Voting

variable {n m k d : ℕ} {I : Type*} [Fintype I]

def reading (e : I → BitString n) (v : I → ℝ) (w : BitString n) : ℝ :=
  ∑ i, v i * chi (e i) w

def energy (v : I → ℝ) : ℝ := ∑ i, v i ^ 2

theorem mass_pos (n : ℕ) : (0:ℝ) < Fintype.card (BitString n) := by positivity

theorem orthogonal (x y : BitString n) :
    ∑ w, (chi x w:ℝ) * chi y w = if x = y then (Fintype.card (BitString n):ℝ) else 0 := by
  rw [rows]
  exact_mod_cast orthogonality x y

theorem square_total (e : I → BitString n) (v : I → ℝ) :
    ∑ w, reading e v w ^ 2 = (Fintype.card (BitString n):ℝ) *
      ∑ i, ∑ j, if e i = e j then v i * v j else 0 := by
  simp only [reading,pow_two,Finset.sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [mul_mul_mul_comm (v i) _ (v j)]
  rw [← mul_sum,orthogonal]
  split <;> ring

theorem second {e : I → BitString n} (he : Function.Injective e) (v : I → ℝ) :
    ∑ w, reading e v w ^ 2 = (Fintype.card (BitString n):ℝ) * energy v := by
  rw [square_total]
  simp [he.eq_iff,energy,pow_two]

def differences (e : I → BitString n) (ij : I × I) := shift (e ij.1) (e ij.2)

def products (v : I → ℝ) (ij : I × I) := v ij.1 * v ij.2

theorem square (e : I → BitString n) (v : I → ℝ) (w : BitString n) :
    reading e v w ^ 2 = reading (differences e) (products v) w := by
  rw [sq,reading,Finset.sum_mul_sum,reading,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [products,differences,chi_comm _ w,chi_shift,Int.cast_mul]
  ring

theorem fourth_total (e : I → BitString n) (v : I → ℝ) :
    ∑ w, reading e v w ^ 4 =
      (Fintype.card (BitString n):ℝ) * ∑ i, ∑ j, ∑ a, ∑ b,
        if shift (e i) (e j) = shift (e a) (e b)
          then (v i * v j) * (v a * v b) else 0 := by
  simp only [show 4 = 2*2 by rfl,pow_mul,square e]
  rw [square_total]
  simp only [Fintype.sum_prod_type,differences,products]
  rfl
end QGCT.Agreement
