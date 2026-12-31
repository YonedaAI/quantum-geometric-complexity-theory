module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Counting sets of arbitrary natural numbers with a total binary digit budget
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n : ℕ} {δ β : ℝ}

open Real (exp log)

def weight (β : ℝ) (i : ℕ) : ℝ := exp (-(log 2 + β) * i.size)

lemma shell (U : Finset ℕ) (β : ℝ) (j : ℕ) :
    (∑ i ∈ U with i.size = j, weight β i) ≤ exp (-β * j) := by
  have hh : (U.filter fun i => i.size = j) ⊆ range (2^j) := by
    intro i hi
    exact mem_range.mpr (Nat.size_le.mp (mem_filter.mp hi).2.le)
  have hs : ((U.filter fun i => i.size = j).card:ℝ) ≤ 2^j := by
    have hb := card_le_card hh
    rw [card_range] at hb
    exact_mod_cast hb
  calc
    _ = ∑ _ ∈ U.filter (fun i => i.size = j), exp (-(log 2 + β) * j) :=
      sum_congr rfl fun i hi => by rw [weight,(mem_filter.mp hi).2]
    _ ≤ 2^j * exp (-(log 2 + β) * j) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = _ := by
      have he : (2:ℝ)^j = exp (j * log 2) := by
        rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
      rw [he,← Real.exp_add]
      congr 1
      ring

lemma geometric (hβ : 0 < β) (n : ℕ) :
    (∑ j ∈ range n, exp (-β*j)) ≤ 1 + 1/β := by
  induction n with
  | zero => simp;positivity
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,mul_zero,Real.exp_zero]
    have he (i : ℕ) : exp (-β * ((i:ℝ)+1)) = exp (-β) * exp (-β * i) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [← Finset.mul_sum]
    have ht := mul_le_mul_of_nonneg_left ih (Real.exp_pos (-β)).le
    suffices h : exp (-β) * (1 + 1/β) ≤ 1/β by linarith only [ht,h]
    rw [Real.exp_neg]
    have hp := Real.exp_pos β
    field_simp
    linarith only [Real.add_one_le_exp β]

lemma weight_sum (U : Finset ℕ) (hβ : 0 < β) :
    ∑ i ∈ U, weight β i ≤ 1 + 1/β := by
  have hh : ∀ i ∈ U, Nat.size i ∈ range (U.sup Nat.size + 1) :=
    fun _ hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hh]
  exact (sum_le_sum fun j _ => shell U β j).trans (geometric hβ _)

lemma partition (U : Finset ℕ) (hβ : 0 < β) :
    (∑ S ∈ U.powerset, ∏ i ∈ S, weight β i) ≤ exp (1 + 1/β) := by
  rw [← prod_add_one]
  refine le_trans ?_ (Real.exp_le_exp.mpr (weight_sum U hβ))
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by unfold weight;positivity) (fun i _ => Real.add_one_le_exp _)

def digits (S : Finset ℕ) : ℕ := ∑ i ∈ S, i.size

lemma weight_product (S : Finset ℕ) (β : ℝ) :
    (∏ i ∈ S, weight β i) = exp (-(log 2 + β) * digits S) := by
  rw [digits,Nat.cast_sum,Finset.mul_sum,Real.exp_sum]
  rfl

/-- The ambient universe of variable names need not be fixed in
advance. Only the total binary size of each set matters. -/
theorem sets_bound (T : Finset (Finset ℕ)) (hβ : 0 < β)
    (ht : ∀ S ∈ T, 8 * digits S ≤ L) :
    (T.card:ℝ) ≤ exp ((log 2 + β) * (L/8:ℝ) + 1 + 1/β) := by
  let U := T.biUnion id
  have hs : T ⊆ U.powerset := by
    intro S hS
    exact mem_powerset.mpr fun i hi => mem_biUnion.mpr ⟨S,hS,hi⟩
  have hm : (T.card:ℝ) * exp (-(log 2 + β) * (L/8:ℝ)) ≤ exp (1+1/β) := by
    refine le_trans ?_ (partition U hβ)
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ?_))
    · refine sum_le_sum (fun S hS => ?_)
      rw [weight_product,Real.exp_le_exp]
      have h₁ : (8:ℝ) * digits S ≤ L := by exact_mod_cast ht S hS
      have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
      exact mul_le_mul_of_nonpos_left (by linarith only [h₁]) (by linarith only [h₂,hβ])
    exact prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  have he := mul_le_mul_of_nonneg_right hm (Real.exp_pos ((log 2+β)*(L/8:ℝ))).le
  rw [mul_assoc,← Real.exp_add,← Real.exp_add,show -(log 2+β)*(L/8:ℝ) +
    (log 2+β)*(L/8:ℝ) = 0 by ring,Real.exp_zero,mul_one] at he
  exact he.trans_eq (by congr 1;ring)

theorem square_root (T : Finset (Finset ℕ)) (hL : 0 < L) (ht : ∀ S ∈ T, 8 * digits S ≤ L) :
    (T.card:ℝ) ≤ exp (log 2 * (L/8:ℝ) + 1 + 2*Real.sqrt (L/8)) := by
  let s := Real.sqrt (L/8)
  have hs : 0 < s := by unfold s;positivity
  have he : s*s = L/8 := Real.mul_self_sqrt (by positivity)
  refine (sets_bound T (show 0 < 1/s by positivity) ht).trans_eq ?_
  change exp _ = exp (log 2 * (L/8:ℝ) + 1 + 2*s)
  rw [← he]
  congr 1
  field_simp
  ring

theorem asymptotic (hδ : 1/8 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ T : Finset (Finset ℕ), (∀ S ∈ T, 8 * digits S ≤ L) →
      T.card < 2 ^ ⌊δ*L⌋₊ := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let β := (4*δ-1/2)*log 2
  have hβ : 0 < β := mul_pos (by linarith only [hδ]) hl
  have ht : Tendsto (fun L : ℕ => β/8*L) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (1 + 1/β + log 2))] with L hh T hT
  have hu : (T.card:ℝ) < 2^⌊δ*L⌋₊ := by
    refine (sets_bound T hβ hT).trans_lt ?_
    have he : (2:ℝ)^⌊δ*L⌋₊ = exp (⌊δ*L⌋₊ * log 2) := by
      rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
    rw [he,Real.exp_lt_exp]
    have hs := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (δ*L)) hl
    unfold β at hh ⊢
    linarith only [hh,hs]
  exact_mod_cast hu

end QGCT.Quantum.SatEntropy
