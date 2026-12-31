module

public import QGCT.NameGrowth.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signed exponential moments for the number of long names

The short and long parts of the name alphabet each have a telescoping
upper bound. Multiplying the entire long part by a positive exponential
allows the tilt itself to have either sign.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Real
open scoped Classical

namespace QGCT.NameGrowth

private def marked (c k : ℕ) (t θ : ℝ) (i : ℕ) : ℝ :=
  exp (-(log 2/8 + t) * (8*i.size + c) + if k < i.size then θ else 0)

private def tail (c : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  scale c ^ 2 / t * exp (-(8*t)*j)

private theorem tail_drop (c j : ℕ) {t : ℝ} (ht : 0 < t) :
    8 * scale c ^ 2 * exp (-(8*t) * ((j:ℝ)+1)) ≤ tail c t j - tail c t (j+1) := by
  let u := exp (-(8*t) * ((j:ℝ)+1))
  have he : exp (-(8*t)*j) = exp (8*t) * u := by
    unfold u
    rw [←exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (8*t)) (show 0 ≤ u from (exp_pos _).le)
  have hd : 8*t*u ≤ exp (-(8*t)*j) - u := by rw [he]; linarith only [hh]
  unfold tail
  rw [Nat.cast_add,Nat.cast_one,←mul_sub]
  exact le_trans (le_of_eq (show 8 * scale c ^ 2 * u = scale c ^ 2 / t * (8*t*u)
    by field_simp)) (mul_le_mul_of_nonneg_left hd (by positivity))

/-- The alphabet with j+1 binary digits is exactly the interval
from 2^j to 2^(j+1). All its entries have the same tilt. -/
private theorem marked_shell (c k j : ℕ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ∑ i ∈ Ico (2^j) (2^(j+1)), marked c k t θ i ≤
      exp (if k < j+1 then θ else 0) * (tail c t j - tail c t (j+1)) := by
  have hsize (i : ℕ) (hi : i ∈ Ico (2^j) (2^(j+1))) : i.size = j+1 := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact le_antisymm (Nat.size_le.mpr hu) (Nat.lt_size.mpr hl)
  have hcard : (Ico (2^j) (2^(j+1)) : Finset ℕ).card = 2^j := by
    rw [Nat.card_Ico,pow_succ]
    omega
  have he : ((2^j:ℕ):ℝ) = exp ((j:ℝ)*log 2) := by
    rw [exp_natCast_mul,exp_log (by norm_num)]
    norm_cast
  have hc : 8 * scale c ^ 2 = exp (-(log 2/8)*c - log 2) := by
    rw [scale,div_pow,pow_two,←exp_add,exp_sub,exp_log (by norm_num)]
    ring_nf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail_drop c j ht) (exp_pos _).le)
  calc
    _ = ∑ _i ∈ (Ico (2^j) (2^(j+1)) : Finset ℕ),
        exp (-(log 2/8 + t) * (8*((j:ℝ)+1) + c) + if k < j+1 then θ else 0) :=
      sum_congr rfl fun i hi => by rw [marked,hsize i hi,Nat.cast_add,Nat.cast_one]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,hcard,he,←exp_add,hc,←exp_add,←exp_add,exp_le_exp]
      linarith only [mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) c)]

private theorem marked_short (c k n : ℕ) {t : ℝ} (ht : 0 < t) (θ : ℝ) (hn : n ≤ k) :
    ∑ i ∈ range (2^n), marked c k t θ i ≤ 1 + tail c t 0 - tail c t n := by
  induction n with
  | zero =>
    simp only [pow_zero,sum_range_one,marked,Nat.size_zero,Nat.cast_zero,mul_zero,zero_add,
      Nat.not_lt_zero,ite_false,add_zero,add_sub_cancel_right,exp_le_one_iff]
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  | succ n ih =>
    have hp : (2:ℕ)^n ≤ 2^(n+1) := by rw [pow_succ]; omega
    have hh := marked_shell c k n ht θ
    rw [ite_eq_right (not_lt.mpr hn),exp_zero,one_mul] at hh
    rw [←sum_range_add_sum_Ico _ hp]
    exact (add_le_add (ih (by omega)) hh).trans_eq (by ring)

/-- Extend the finite alphabet through k+L digits. This also covers a
cutoff beyond every name occurring in an admissible set. -/
private theorem marked_sum (c k L : ℕ) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ∑ i ∈ range (2^(k+L)), marked c k t θ i ≤
      1 + tail c t 0 - tail c t k + exp θ * tail c t k := by
  have hu : ∑ i ∈ range (2^(k+L)), marked c k t θ i ≤
      1 + tail c t 0 - tail c t k + exp θ * (tail c t k - tail c t (k+L)) := by
    induction L with
    | zero =>
      simpa only [Nat.add_zero,sub_self,mul_zero,add_zero] using marked_short c k k ht θ le_rfl
    | succ L ih =>
      have hp : (2:ℕ)^(k+L) ≤ 2^(k+L+1) := by rw [pow_succ]; omega
      have hh := marked_shell c k (k+L) ht θ
      rw [ite_eq_left (by omega : k < k+L+1)] at hh
      rw [←Nat.add_assoc,←sum_range_add_sum_Ico _ hp]
      exact (add_le_add ih hh).trans_eq (by ring)
  refine hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_self _ ?_)
    (exp_pos _).le) _)
  unfold tail
  positivity

private theorem marked_product (c k : ℕ) (t θ : ℝ) (S : Finset ℕ) :
    (∏ i ∈ S, marked c k t θ i) =
      exp (-(log 2/8 + t) * cost c S + θ * longNames k S) := by
  have he : (∑ i ∈ S, if k < i.size then θ else 0) = θ * longNames k S := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  unfold marked
  rw [←Real.exp_sum,sum_add_distrib,he,←mul_sum,cost,Nat.cast_sum]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

private theorem marked_bound {c L k : ℕ} {t : ℝ} (ht : 0 < t) (θ r : ℝ)
    {F : Finset (Finset ℕ)} (hf : F ⊆ family c L)
    (h : ∀ S ∈ F, r ≤ θ * (longNames k S : ℝ)) :
    (F.card:ℝ) * exp (-(log 2/8 + t) * L + r) ≤
      exp (1 + tail c t 0 - tail c t k + exp θ * tail c t k) := by
  have hsub : F ⊆ (range (2^(k+L))).powerset := by
    intro S hs
    have hS := mem_powerset.mp (mem_filter.mp (hf hs)).1
    exact mem_powerset.mpr (hS.trans
      (range_mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))))
  have hp : (∑ S ∈ (range (2^(k+L))).powerset, ∏ i ∈ S, marked c k t θ i) ≤
      exp (1 + tail c t 0 - tail c t k + exp θ * tail c t k) := by
    rw [←prod_add_one]
    refine le_trans ?_ (exp_le_exp.mpr (marked_sum c k L ht θ))
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => by unfold marked; positivity) (fun _ _ => add_one_le_exp _)
  refine le_trans ?_ hp
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ?_))
  · refine sum_le_sum fun S hs => ?_
    rw [marked_product,exp_le_exp]
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    exact add_le_add (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (mem_family.mp (hf hs))) (by linarith)) (h S hs)
  exact prod_nonneg fun _ _ => (exp_pos _).le

/-- A single bound for upper and lower deviations of the long-name count.
The family can be any subfamily obeying the signed threshold. -/
theorem tilted {c L k : ℕ} (hL : 0 < L) (θ r : ℝ)
    {F : Finset (Finset ℕ)} (hf : F ⊆ family c L)
    (h : ∀ S ∈ F, r ≤ θ * (longNames k S : ℝ)) :
    (F.card : ℝ) ≤ exp (MainTerm c L + 1 +
      (exp θ - 1) * profile c ((k:ℝ) / √(L:ℝ)) * √(L:ℝ) - r) := by
  let t := scale c / √(L:ℝ)
  have hs := scale_pos c
  have hr : 0 < √(L:ℝ) := by positivity
  have ht : 0 < t := div_pos hs hr
  have hx : scale c ^ 2 / t = scale c * √(L:ℝ) := by unfold t; field_simp
  have h₀ : tail c t 0 = scale c * √(L:ℝ) := by simp [tail,hx]
  have hk : tail c t k = profile c ((k:ℝ) / √(L:ℝ)) * √(L:ℝ) := by
    have he : -(8*t)*k = -(8*scale c) * ((k:ℝ) / √(L:ℝ)) := by unfold t; ring
    rw [tail,hx,he,profile]
    ring
  have h₁ : t * L = scale c * √(L:ℝ) := by
    rw [show t = scale c / √(L:ℝ) from rfl,div_mul_eq_mul_div,div_eq_iff hr.ne',
      mul_assoc,Real.mul_self_sqrt (by positivity)]
  have hh := marked_bound ht θ r hf h
  rw [←le_div_iff₀ (exp_pos _),←exp_sub,h₀,hk] at hh
  refine hh.trans_eq ?_
  unfold MainTerm
  congr 1
  linarith only [h₁]

end QGCT.NameGrowth
