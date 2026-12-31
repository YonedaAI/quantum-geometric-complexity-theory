module

public import QGCT.Masking.QueryVectorCapacity

/-!
# The one-site test bounds the number of uncovered rows away from the precision endpoint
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

theorem Comparison.missing_scaled (h : Comparison k x ε y δ F G)
    (hx : 8≤x) (he : ε≤1/2) : x*(#(uncovered F G):ℝ) ≤ 2*ε*2^n := by
  let c := ⌊x/2⌋₊
  have hc : 2*(c:ℝ) ≤ x := by
    linarith only [Nat.floor_le (by linarith : 0≤x/2)]
  have hl : 3*x ≤ 8*(c:ℝ) := by
    have hh : x/2 < (c:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hx]
  have hu : (#(uncovered F G):ℝ)/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast uncovered_le F G
  have hh := Noise.scaled_bernoulli (by positivity) hu
    (show ε/2≤1 by linarith only [he]) (h.occupancy hc)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  have hb := mul_le_mul_of_nonneg_left (show 3/4≤1-ε/2 by linarith only [he])
    (by positivity : 0≤c*(#(uncovered F G):ℝ))
  have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) #(uncovered F G))
  linarith only [hh,hb,hm,show 0≤(c:ℝ)*#(uncovered F G) by positivity]

theorem Comparison.budget (h : Comparison k (v^n) (1/b^n) y δ F G)
    (hv : 0<v) (hb : 0<b) (hr : v*b≤2) (hx : 8≤v^n) (he : 1/b^n≤1/2) :
    #(uncovered F G) ≤ rowBudget v b n*4 := by
  have hh := h.missing_scaled hx he
  have hw : (#(uncovered F G):ℝ) ≤ 2*(2/(v*b))^n := by
    rw [div_pow,mul_pow]
    field_simp at hh ⊢
    linarith only [hh]
  have ht := Nat.lt_floor_add_one ((2/(v*b))^n)
  have hl : 1 ≤ (2/(v*b))^n := one_le_pow₀ ((one_le_div (by positivity)).mpr hr)
  have hp : (1:ℝ) ≤ ⌊(2/(v*b))^n⌋₊ := by
    exact_mod_cast Nat.le_floor (show ((1:ℕ):ℝ) ≤ (2/(v*b))^n by simpa)
  unfold rowBudget
  exact_mod_cast show (#(uncovered F G):ℝ) ≤ (⌊(2/(v*b))^n⌋₊:ℝ)*4 from
    by linarith only [hw,ht,hp]

theorem coord_le (F : BitString n → BitString j) : (coordinates F).ncard ≤ j := by
  rw [coordinates,← Set.image_univ]
  exact (Set.ncard_image_le ..).trans (by simp)

theorem Comparison.coordinate_bound (h : Comparison k (v^n) (1/b^n) y δ F G)
    (hv : 0<v) (hb : 0<b) (hr : v*b≤2) (hx : 8≤v^n) (he : 1/b^n≤1/2) :
    (coordinates F).ncard ≤ ((coordinates G).ncard+1) * (min j (2^rowBudget v b n))^4 := by
  rcases le_total j (2^rowBudget v b n) with hj|hj
  · rw [min_eq_left hj]
    exact (coord_le F).trans ((Nat.le_self_pow (by decide : 4≠0) j).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  rw [min_eq_right hj,← pow_mul]
  exact (output_count F G).trans (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_right (by decide) (h.budget hv hb hr hx he)))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
