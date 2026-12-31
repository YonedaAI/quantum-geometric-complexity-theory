module

public import QGCT.Walsh.Panel
public import QGCT.Contrast.Dual
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

/-!
# Orthogonality and energy on any subset of columns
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

open scoped RealInnerProductSpace
open Cslib.BitString (signVal signVal_xor signVal_mul_self)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Board (d : ℕ) := Matrix (BitString d) (BitString d) ℝ

def kernel (c : Bool) (x y : BitString d) : ℝ := signVal (c ^^ (x ⬝ᵥ y))

theorem unit (c : Bool) (x y : BitString d) :
    kernel c x y * kernel c x y = 1 := signVal_mul_self _

theorem cancel (u v : BitString d) : u+v = 0 ↔ u = v := by
  rw [funext_iff,funext_iff (f := u) (g := v)]
  apply forall_congr'
  intro i
  change u i + v i = (false:Bool) ↔ u i = v i
  cases u i <;> cases v i <;> decide

theorem orthogonal (c : Bool) (y z : BitString d) :
    ∑ x : BitString d, kernel c x y * kernel c x z =
      if y = z then (2:ℝ)^d else 0 := by
  have h (x : BitString d) : kernel c x y * kernel c x z = signVal ((y+z) ⬝ᵥ x) := by
    rw [kernel,kernel,add_dotProduct,Bool.add_eq_xor,dotProduct_comm y,dotProduct_comm z,
      signVal_xor,signVal_xor,signVal_xor,mul_mul_mul_comm,signVal_mul_self,one_mul]
  simp only [h]
  have hh := BitString.sum_ite_dotProduct (R:=ℝ) (y+z)
  simpa only [signVal,Fintype.card_fin,cancel] using hh

theorem energy (c : Bool) (S : Finset (BitString d)) (v : BitString d → H) :
    (∑ i, ‖∑ j ∈ S, kernel c i j • v j‖^2) = (2:ℝ)^d * ∑ j ∈ S, ‖v j‖^2 := by
  simp only [←real_inner_self_eq_norm_sq,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,←mul_assoc]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  simp [←sum_mul,orthogonal,ite_mul,hj]

def pairing (A : Board d) (c : Bool) (S : Finset (BitString d)) :=
  ∑ i, ∑ j ∈ S, kernel c i j * A i j

def mass (A : Board d) (S : Finset (BitString d)) :=
  ∑ j ∈ S, ∑ i, (A i j)^2

theorem certificate {A : Board d} {u v : BitString d → H}
    (ha : ∀ i j, ⟪u i,v j⟫ = A i j) (c : Bool) (S : Finset (BitString d)) :
    (pairing A c S)^2 ≤ (∑ i, ‖u i‖^2) * ((2:ℝ)^d * ∑ j ∈ S, ‖v j‖^2) := by
  have h := Contrast.cauchy u (fun i => ∑ j ∈ S, kernel c i j • v j)
  rw [energy] at h
  simpa only [inner_sum,real_inner_smul_right,ha,pairing] using h

theorem dual (A : Board d) (c : Bool) (S : Finset (BitString d)) :
    (pairing A c S)^2 ≤ A.rank * ((2:ℝ)^d * mass A S) := by
  obtain ⟨_,u,v,h,hu,hv⟩ := Factorization.coordinates A
  simpa only [hu,hv,mass] using certificate h c S
end QGCT.Walsh
