module

public import QGCT.Walsh.Price

/-!
# An explicit flat real basis with flat Walsh transform in even dimension
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

open Cslib.BitString (signVal signVal_xor signVal_mul_self)

def splitSign (x : BitString (d+d)) :=
  signVal ((fun i : Fin d => x (Fin.castAdd d i)) ⬝ᵥ
    (fun i : Fin d => x (Fin.natAdd d i)))

theorem split_unit (x : BitString (d+d)) : splitSign x * splitSign x = 1 :=
  signVal_mul_self _

theorem split_apply (x y : BitString d) :
    splitSign (Fin.append x y) = kernel false x y := by
  simp only [splitSign,kernel,Fin.append_left,Fin.append_right,Bool.false_xor]

theorem separated_kernel (x y u v : BitString d) :
    kernel false (Fin.append x y) (Fin.append u v) =
      kernel false x u * kernel false y v := by
  simp only [kernel,dotProduct,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Bool.false_xor,Bool.add_eq_xor,signVal_xor]

theorem symmetric_kernel (x y : BitString d) : kernel false x y = kernel false y x := by
  rw [kernel,kernel,dotProduct_comm]

theorem evaluate (x y : BitString d) :
    ∑ u, ∑ v, kernel false (Fin.append x y) (Fin.append u v) * splitSign (Fin.append u v)
      = (2:ℝ)^d * kernel false x y := by
  have h (u : BitString d) :
      (∑ v, kernel false (Fin.append x y) (Fin.append u v) * splitSign (Fin.append u v)) =
        kernel false x u * (if y = u then (2:ℝ)^d else 0) := by
    simp only [separated_kernel,split_apply,mul_assoc,←mul_sum]
    congr 1
    rw [← orthogonal false y u]
    exact sum_congr rfl fun j _ => by
      rw [symmetric_kernel y j,symmetric_kernel u j]
  simp only [h,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [mul_comm]

theorem transform (x : BitString (d+d)) :
    ∑ y, kernel false x y * splitSign y = (2:ℝ)^d * splitSign x := by
  let e : (BitString d × BitString d) ≃ BitString (d+d) := Fin.appendEquiv d d
  obtain ⟨⟨l,r⟩,rfl⟩ := e.surjective x
  rw [← e.sum_comp,Fintype.sum_prod_type]
  change (∑ u, ∑ v, kernel false (Fin.append l r) (Fin.append u v) * splitSign (Fin.append u v)) =
    (2:ℝ)^d * splitSign (Fin.append l r)
  rw [evaluate,split_apply]

def left (j x : BitString (d+d)) := splitSign (x+j)
def right (j y : BitString (d+d)) := kernel false j y * splitSign y

theorem row_unit (j x : BitString (d+d)) : (left j x)^2 = 1 := by
  rw [left,sq,split_unit]

theorem col_unit (j y : BitString (d+d)) : (right j y)^2 = 1 := by
  rw [right,sq,mul_mul_mul_comm,split_unit,unit,mul_one]

theorem relation (j x : BitString (d+d)) :
    ∑ y, kernel false x y * right j y = (2:ℝ)^d * left j x := by
  rw [left,←transform]
  refine sum_congr rfl fun i _ => ?_
  simp only [right,kernel,add_dotProduct,Bool.false_xor,Bool.add_eq_xor,signVal_xor,mul_assoc]

theorem right_orthogonal (j k : BitString (d+d)) :
    ∑ y, right j y * right k y = if j = k then (2:ℝ)^(d+d) else 0 := by
  rw [← orthogonal false]
  refine sum_congr rfl fun y _ => ?_
  rw [right,right,mul_mul_mul_comm,split_unit,mul_one,symmetric_kernel j y,symmetric_kernel k y]
end QGCT.Walsh
