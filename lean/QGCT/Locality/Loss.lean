module

public import QGCT.Locality.Expect

/-!
# Geometrically shrinking row sets with summable loss of weight
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

open Cslib.BitString.LinearHash

variable {I : Type*} (w : I → ℝ) (J : Finset I) (R : I → Finset (BitString n))

theorem mass_mono (hw : ∀ i, 0 ≤ w i) {J T : Finset I} (ht : T ⊆ J) :
    mass w T ≤ mass w J :=
  sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => hw i)

theorem mass_pos (hw : ∀ i, 0 ≤ w i) : 0 ≤ mass w J :=
  sum_nonneg (fun i _ => hw i)

def spanBits (r : ℕ) := 4*(r+1)
def bits (r t : ℕ) := r+t+6

theorem compress_rows (r : ℕ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i ∈ J, (R i).card ≤ 4^r) :
    ∃ (H : Fin (spanBits r) → BitString n) (T : Finset I), T ⊆ J ∧
      (∀ i ∈ T, Set.InjOn (hash H) ↑(R i)) ∧ 15*mass w J ≤ 16*mass w T := by
  obtain ⟨H,T,ht,hc,he⟩ := keep w J R (spanBits r) 0 hw hR
  refine ⟨H,T,ht,fun i hi => none_repeated (hc i hi),?_⟩
  push_cast at he
  have hp : (2:ℝ)^spanBits r = 16 * (4^r)^2 := by
    rw [spanBits,Nat.mul_succ,pow_add,pow_mul,← pow_mul (4:ℝ) r 2,mul_comm r 2,pow_mul]
    norm_num
    ring
  rw [hp,zero_add,mul_one] at he
  apply le_of_mul_le_mul_left _ (show 0 < ((4:ℝ)^r)^2 by positivity)
  linarith

theorem shrink (r t : ℕ) (hw : ∀ i, 0 ≤ w i) (hR : ∀ i ∈ J, (R i).card ≤ 4^(t+1)) :
    ∃ (H : Fin (bits r t) → BitString n) (T : Finset I), T ⊆ J ∧
      (∀ i ∈ T, (residue (hash H) (R i)).card ≤ 4^t) ∧
      4*(2:ℝ)^r * (mass w J - mass w T) ≤ (2:ℝ)^t * mass w J := by
  obtain ⟨H,T,ht,hc,he⟩ := keep w J R (bits r t) (4^t) hw hR
  refine ⟨H,T,ht,hc,?_⟩
  push_cast at he
  have hx : (2:ℝ)^bits r t * 4^t * (mass w J - mass w T) ≤ (4^(t+1))^2 * mass w J :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
      (sub_nonneg.mpr (mass_mono w hw ht))) he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (16:ℝ)*2^t*4^t)
  unfold bits at hx
  rw [pow_add,pow_add,pow_succ (4:ℝ) t] at hx
  convert hx using 1
  · ring
  rw [show (4:ℝ)^t = (2^t)^2 by rw [← pow_mul,mul_comm t,pow_mul]; norm_num]
  ring

end QGCT.Locality
