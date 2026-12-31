module

public import QGCT.Masking.QueryVectorTilt

/-!
# Exponential counting for half-alphabet tests on selected coordinates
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

namespace Tilt

variable {u t : ℕ}

variable {P : BitString j → BitString j → Prop} {M : Finset (BitString j)}

def weight (M : Finset (BitString j)) (P : BitString j → BitString j → Prop) (t : ℕ)
    (x z : BitString j) : ℝ :=
  if x ∈ M then if P x z then 1 + step t else 1 - step t else 1

theorem weight_nonneg (x z : BitString j) : 0 ≤ weight M P t x z := by
  have := step_pos t
  have := step_le t
  unfold weight
  split_ifs <;> linarith

theorem weight_sum (hj : 0 < j) (h : Half P) (x : BitString j) :
    ∑ z, weight M P t x z ≤ 2^j := by
  by_cases hx : x ∈ M
  · simp only [weight,hx,ite_true]
    rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    let a := #{z | P x z}
    let b := #{z | ¬P x z}
    have he : a + b = 2^j := by
      have ht := card_filter_add_card_filter_not (s:=univ) (P x)
      rwa [card_univ,rows] at ht
    have hh : 2*a ≤ 2^j := (Nat.mul_le_mul_left 2 (h x)).trans
      (by rw [← pow_succ',Nat.sub_add_cancel hj])
    have hc : (a:ℝ) + b = 2^j := by exact_mod_cast he
    have hd : (a:ℝ) ≤ b := by exact_mod_cast (show a≤b by omega)
    change (a:ℝ)*(1+step t) + b*(1-step t) ≤ _
    linarith only [hc,mul_le_mul_of_nonneg_right hd (step_pos t).le]
  simp [weight,hx]

def miss (M : Finset (BitString j)) (P : BitString j → BitString j → Prop) (U : Payload j) :=
  #{x ∈ M | ¬P x (U x)}

def ball (M : Finset (BitString j)) (P : BitString j → BitString j → Prop) (t u : ℕ) :=
  univ.filter fun U => miss M P U ≤ radius t u

theorem weight_lower (hm : #M = span t u) {U : Payload j} (hU : U ∈ ball M P t u) :
    (2:ℝ)^u ≤ ∏ x, weight M P t x (U x) := by
  unfold weight
  rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_ite,prod_const,prod_const]
  have hh := card_filter_add_card_filter_not (s:=M) (fun x => P x (U x))
  rw [hm] at hh
  have ht := boost (mem_filter.mp hU).2
  unfold miss at ht
  rw [← hh,Nat.add_sub_cancel] at ht
  exact ht

theorem ball_count (hj : 0<j) (hm : #M = span t u) (h : Half P) :
    #(ball M P t u) * 2^u ≤ Fintype.card (Payload j) := by
  let S := ball M P t u
  have ht : (#S:ℝ) * 2^u ≤ (Fintype.card (Payload j):ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum fun U hU => weight_lower hm hU)
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun U _ _ => prod_nonneg fun x _ => weight_nonneg _ _))
    rw [← Fintype.prod_sum]
    apply le_trans (b:=∏ _x : BitString j, (2:ℝ)^j)
      (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => weight_nonneg _ _)
        (fun x _ => weight_sum hj h x))
    simp [Payload]
  exact_mod_cast ht


end Tilt

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
