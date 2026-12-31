module

public import QGCT.Masking.QueryVectorJointRank

/-!
# Quadratic logarithmic counts for all auxiliary pools and all field characteristics
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

theorem scaled_count (hk : k=2^p) (hn : n≤3*k) (hs : m≤6*k) :
    classExponent n m ≤ 16000*(p+1)*k^2 := by
  have hp : 0<k := by rw [hk]; positivity
  have hu : 4*(m+1)+n ≤ 2^(p+5) := by rw [pow_add,← hk];norm_num;omega
  have hl := Nat.log_mono_right (b:=2) hu
  rw [Nat.log_pow (by decide)] at hl
  unfold classExponent
  apply (Nat.add_le_add_right (Nat.mul_le_mul
    (show Nat.log 2 (4*(m+1)+n)*2+10 ≤ 2*(p+5)+10 by omega)
    (Nat.pow_le_pow_left (show 4*(m+1)≤28*k by omega) 2)) 1).trans
  nlinarith only [show 1≤k^2 by exact Nat.one_le_pow _ _ hp, Nat.zero_le (p*k^2)]

theorem quadratic (hk : k=2^p) (hn : n≤k) (hj : j≤n) :
    conflictCost n j k ≤ 100000*(p+1)*k^2 := by
  have hp : 0<k := by rw [hk];positivity
  have hc : Cube.cost (j+(j+(n+k))) ≤ 37*k^2 := by
    let a := j+(j+(n+k))
    have ha : a≤4*k := by unfold a;omega
    change a*a+a+(a*a+1) ≤ _
    nlinarith only [Nat.mul_le_mul ha ha,ha,show 1≤k from hp]
  have hh (x y : ℕ) (hx : x≤3*k) (hy : y≤6*k) :
      classExponent x y ≤ 16000*(p+1)*k^2 := scaled_count hk hx hy
  have h₁ : colorCost j k ≤ 16000*(p+1)*k^2 := hh _ _ (by omega) (by omega)
  have h₂ : charges n k ≤ 16000*(p+1)*k^2 := hh _ _ (by omega) (by omega)
  have h₃ := hh (j+j) (k+4*j) (by omega) (by omega)
  have h₄ := hh n k (by omega) (by omega)
  unfold conflictCost frameCost challengeCost
  nlinarith only [h₁,h₂,h₃,h₄,hc,hn,show 1≤k from hp,Nat.zero_le (p*k^2)]

variable {κ : ℝ}

theorem conflict_room (hκ : 0<κ) (he : 2*κ<β) :
    ∀ᶠ n in atTop, ∀ j≤n, width κ n≤n →
      conflictCost n j (2^width κ n) ≤ 2^width β n := by
  filter_upwards [exponential_room (sub_pos.mpr he)
    (show PolynomiallyBounded (fun n => 100000*(n+1)) by fun_prop),
    exponential_room hκ (show PolynomiallyBounded (fun n => n) by fun_prop)] with n hn hk
  intro j hj hp
  apply (quadratic rfl hk hj).trans
  apply (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 100000
    (Nat.succ_le_succ hp)).trans hn)).trans
  rw [← pow_mul,← pow_add,mul_comm (width κ n),add_comm]
  exact Nat.pow_le_pow_right (by decide)
    (allowance_width (k:=2) (sub_pos.mpr he) hκ (by push_cast;linarith) n)

theorem class_room (hκ : 0<κ) (he : 2*κ<β) :
    ∀ᶠ n in atTop, ∀ j≤n, width κ n≤n → let k := 2^width κ n
      classExponent j k+(n+1+classExponent n k) ≤ 2^width β n := by
  filter_upwards [exponential_room (sub_pos.mpr he) (show
    PolynomiallyBounded (fun n => 33000*(n+1)) by fun_prop), exponential_room hκ
    (show PolynomiallyBounded (fun n => n) by fun_prop)] with n hn hk
  intro j hj hp k
  have hb : n≤k := hk
  have h₁ := scaled_count (show k=2^width κ n from rfl) (n:=j) (m:=k) (by omega) (by omega)
  have h₂ := scaled_count (show k=2^width κ n from rfl) (n:=n) (m:=k) (by omega) (by omega)
  apply le_trans (b:=33000*(n+1)*k^2)
  · have hh := Nat.mul_le_mul_right (k^2) (Nat.succ_le_succ hp)
    have hl : 1 ≤ k^2 := by unfold k; exact Nat.one_le_pow _ _ (by positivity)
    nlinarith only [h₁,h₂,hh,Nat.mul_le_mul_left (n+1) hl]
  apply (Nat.mul_le_mul_right _ hn).trans
  unfold k
  rw [← pow_mul,← pow_add,mul_comm (width κ n),add_comm]
  exact Nat.pow_le_pow_right (by decide)
    (allowance_width (k:=2) (sub_pos.mpr he) hκ (by push_cast;linarith) n)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
