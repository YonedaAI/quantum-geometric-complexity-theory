module

public import QGCT.Walsh.Energy

/-!
# Least squared error on retained Walsh columns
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

def loss (A B : Board d) (S : Finset (BitString d)) :=
  ∑ j ∈ S, ∑ i, (B i j - A i j)^2

def exactMatrix (c : Bool) : Board d := Matrix.of (kernel c)

theorem column_energy (c : Bool) (y : BitString d) :
    ∑ i, (kernel c i y)^2 = (2:ℝ)^d := by
  simpa [sq] using orthogonal c y y

theorem expand (A : Board d) (c : Bool) (S : Finset (BitString d)) :
    loss A (exactMatrix c) S =
      (2:ℝ)^d * S.card - 2*pairing A c S + mass A S := by
  have h : S.card • (2:ℝ)^d = (2:ℝ)^d * S.card := by rw [nsmul_eq_mul,mul_comm]
  simp only [loss,exactMatrix,Matrix.of_apply,sub_sq,sum_add_distrib,sum_sub_distrib,
    column_energy,sum_const,h,mul_assoc,←mul_sum,mass,pairing]
  rw [sum_comm (s:=S) (t:=univ)]

theorem estimate {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    2*z ≤ x+y := by
  have h : (2*z)^2 ≤ (x+y)^2 := by nlinarith only [hz,sq_nonneg (x-y)]
  exact le_of_sq_le_sq h (by positivity)

theorem distance (A : Board d) (c : Bool) (S : Finset (BitString d)) :
    (2:ℝ)^d * S.card ≤ (2:ℝ)^d * A.rank + loss A (exactMatrix c) S := by
  have hy : 0 ≤ mass A S := by unfold mass; positivity
  have hh : (pairing A c S)^2 ≤ (2:ℝ)^d * A.rank * mass A S :=
    (dual A c S).trans_eq (by ring)
  have he := estimate (by positivity) hy hh
  rw [expand]
  linarith

theorem loss_mono (A B : Board d) {S T : Finset (BitString d)} (h : S ⊆ T) :
    loss A B S ≤ loss A B T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem loss_eq (A B C : Board d) (S : Finset (BitString d))
    (h : ∀ y ∈ S, ∀ x, B x y = C x y) : loss A B S = loss A C S :=
  sum_congr rfl fun j hj => sum_congr rfl fun i _ => by rw [h j hj]
end QGCT.Walsh
