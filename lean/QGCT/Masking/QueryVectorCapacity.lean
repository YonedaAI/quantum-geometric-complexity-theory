module

public import QGCT.Masking.QueryVectorSpread

/-!
# A second necessary condition when the assays have no exact one-site data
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

def rowBudget (v b : ℝ) (n : ℕ) := ⌊(2/(v*b))^n⌋₊

def Capacity (A W : ℕ → ℕ) (v b : ℝ) :=
  Fits A (fun n => min (W n) (2^rowBudget v b n))

theorem row_le (hv : 1≤v) (hb : 1≤b) (n : ℕ) : rowBudget v b n ≤ 2^n := by
  have hh : 1≤v*b := one_le_mul_of_one_le_of_one_le hv hb
  apply Nat.floor_le_of_le
  push_cast
  exact pow_le_pow_left₀ (by positivity) (div_le_self (by norm_num) hh) _

theorem cost_of_rows (hu : 0<u) (ha : 0<a) (hs : u*a≤v*b)
    (h : d ≤ rowBudget v b n) : u^n*(d:ℝ)/2^n ≤ 1/a^n := by
  have hh := (Nat.cast_le (α:=ℝ)).mpr h
  have hp : 0<v*b := (mul_pos hu ha).trans_le hs
  have ht := hh.trans (Nat.floor_le (by positivity : 0≤(2/(v*b))^n))
  have hr := ht.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hs) _)
  rw [div_pow,mul_pow,le_div_iff₀ (by positivity)] at hr
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (u^n),mul_assoc]
  exact hr

theorem spread_views (hv : 1≤v) (hb : 1≤b) (hu : 0<u) (ha : 0<a) (hs : u*a≤v*b)
    (n w : ℕ) : ∃ F : BitString n → BitString w,
      min w (2^rowBudget v b n) ≤ (coordinates F).ncard ∧
        Views 0 v b u a F (blank n w) := by
  obtain ⟨F,hf,hh⟩ := spread n w (row_le hv hb n)
  exact ⟨F,hh,compare_blank F (by positivity)
    (cost_of_rows (zero_lt_one.trans_le hv) (zero_lt_one.trans_le hb) le_rfl hf)
    (cost_of_rows hu ha hs hf)⟩

theorem Mode.Retained.capacity {π : Mode} (h : π.Retained A W α 0 v b u a)
    (hA : Base A) (hl : α≤1) (hv : 1≤v) (hb : 1≤b) (hu : 0<u) (ha : 0<a)
    (hs : u*a≤v*b) : Capacity A W v b := by
  choose F hF using fun n => spread_views hv hb hu ha hs n (W n)
  let G : Sequences W := fun n => blank n (W n)
  have hg : π.Small A G := by
    apply (hA.poly (show PolynomiallyBounded (fun _ => 1) by fun_prop)).weaken
    exact Eventually.of_forall fun n => (π.burst_le _ _).trans (zero_size n)
  have hf : π.Small A F := by
    apply (h F G ?_).mpr hg
    filter_upwards with n
    refine ⟨fun i => ?_,(hF n).2⟩
    obtain ⟨P⟩ := chart_of_le (within hl n)
    exact Tree.fixed (P:=P) (fun _ _ _ => rfl) _
  apply (hA.sum (hA.poly (show PolynomiallyBounded id by fun_prop)) hf).weaken
  exact Eventually.of_forall fun n => (hF n).1.trans (π.count _)

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
