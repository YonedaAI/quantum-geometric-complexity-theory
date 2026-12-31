module

public import QGCT.Masking.QueryVectorTwo

/-!
# Two single-site support tests control the growth in distinct output coordinates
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

variable {D : ℕ → ℕ}

def sampleSize (k : ℕ) (v : ℝ) (n : ℕ) := if 0<k then 1 else ⌊v^n/2⌋₊
def sampleError (k : ℕ) (b : ℝ) (n : ℕ) : ℝ := if 0<k then 0 else 1/b^n

def Survey (k : ℕ) (v b : ℝ) (F G : BitString n → BitString j) :=
  1 - sampleError k b n / 2 ≤ (1 - (#(uncovered F G):ℝ)/2^n)^sampleSize k v n

theorem Comparison.survey (h : Comparison k (v^n) (1/b^n) y δ F G)
    (hv : 0<v) : Survey k v b F G := by
  by_cases hk : 0<k
  · simp [Survey,sampleError,sampleSize,hk,h.synchronous.rows hk]
  simp only [Survey,sampleError,sampleSize,ite_eq_right hk]
  apply h.occupancy
  linarith only [Nat.floor_le (by positivity : 0≤v^n/2)]

theorem Survey.rows (h : Survey k v b F G) (hk : 0<k) : #(uncovered F G) = 0 := by
  simp only [Survey,sampleError,sampleSize,ite_eq_left hk,pow_one,zero_div,sub_zero] at h
  by_contra hn
  have ht := div_pos (Nat.cast_pos (α:=ℝ) |>.mpr (Nat.pos_of_ne_zero hn)) (by positivity : 0<(2:ℝ)^n)
  linarith only [ht,h]

theorem Survey.approx (h : Survey 0 v b F G) (hv : 0<v) (hb : 0<b)
    (hx : 8≤v^n) (he : 1/b^n≤1/2) : #(uncovered F G) ≤ rowBudget v b n * 2 + 1 := by
  let c := ⌊v^n/2⌋₊
  have hl : 3*v^n ≤ 8*(c:ℝ) := by
    have hh : v^n/2 < (c:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,hx]
  have hu : (#(uncovered F G):ℝ)/2^n ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast uncovered_le F G
  have ho : 1-1/b^n/2 ≤ (1-(#(uncovered F G):ℝ)/2^n)^c := h
  have hh := Noise.scaled_bernoulli (by positivity) hu
    (show 1/b^n/2≤1 by linarith only [he]) ho
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) #(uncovered F G))
  have ht := mul_le_mul_of_nonneg_left (show 3/4≤1-1/b^n/2 by linarith only [he])
    (by positivity : 0≤c*(#(uncovered F G):ℝ))
  have hz : v^n*(#(uncovered F G):ℝ) ≤ 2*(1/b^n)*2^n := by
    linarith only [hh,hm,ht,show 0≤(c:ℝ)*#(uncovered F G) by positivity]
  have hw : (#(uncovered F G):ℝ) ≤ 2*(2/(v*b))^n := by
    rw [div_pow,mul_pow]
    field_simp at hz ⊢
    linarith only [hz]
  have hx' : (#(uncovered F G):ℝ) < ((rowBudget v b n*2+2:ℕ):ℝ) := by
    unfold rowBudget
    push_cast
    linarith only [hw,Nat.lt_floor_add_one ((2/(v*b))^n)]
  exact Nat.le_of_lt_succ (by exact_mod_cast hx')

theorem Survey.coordinate_bound (h : Survey 0 v b F G) (hv : 0<v) (hb : 0<b)
    (hx : 8≤v^n) (he : 1/b^n≤1/2) :
    (coordinates F).ncard ≤ ((coordinates G).ncard+1) * ((min j (2^rowBudget v b n))^2*2) := by
  rcases le_total j (2^rowBudget v b n) with hj|hj
  · rw [min_eq_left hj]
    exact (coord_le F).trans ((Nat.le_self_pow (by decide : 2≠0) j).trans
      ((Nat.le_mul_of_pos_right _ (by decide)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  rw [min_eq_right hj,← pow_mul,← pow_succ]
  exact (output_count F G).trans (Nat.mul_le_mul (Nat.le_succ _)
    (Nat.pow_le_pow_right (by decide) (h.approx hv hb hx he)))

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
