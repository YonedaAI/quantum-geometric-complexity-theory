module

public import QGCT.Cuts.Total

/-!
# Universal ceiling for the full price of every truth table together
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

variable {I : Type*} [Fintype I]

theorem explicit_gain : Gain (3001^3) := by
  refine ⟨by norm_num,fun t => ?_⟩
  have he : (1+1/3001:ℝ)^3 ≤ 1001/1000 := by norm_num
  have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/3001) t
  have ht : (t:ℝ) ≤ 3001*(1+1/3001:ℝ)^t := by linarith
  calc
    _ ≤ (3001*(1+1/3001:ℝ)^t)^3 := pow_le_pow_left₀ (by positivity) ht _
    _ = 3001^3 * ((1+1/3001:ℝ)^3)^t := by rw [mul_pow,← pow_mul,mul_comm t,← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he t) (by norm_num)

def constant : ℝ := 2163601*3001^3

theorem ceiling (p : Model n I) (h : ∀ j, (p.row j).points.card ≤ k)
    (hk : k ≤ 2^n) :
    (k:ℝ)^2 * ((p.fee univ).value Set.univ - (p.fee univ).value (inputs n)) ≤
      constant * 4^k := by
  have hu : k ≤ (univ : Finset (BitString n)).card := by rwa [card_univ,Moments.rows]
  choose R hr _ he using fun j => exists_subsuperset_card_eq
    (subset_univ (p.row j).points) (h j) hu
  have ht := across explicit_gain p R hr he
  rw [top p R hr he] at ht
  have hb := mul_le_mul_of_nonneg_left (bottom p R) (sq_nonneg (k:ℝ))
  have hl : (k:ℝ)^2 ≤ 3001^3 * (4:ℝ)^k :=
    (square_cost explicit_gain k).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) k)
        (by norm_num))
  unfold constant
  linarith only [ht,hb,hl]

theorem any_width (p : Model n I) (h : ∀ j, (p.row j).points.card ≤ k) :
    let m := min k (2^n)
    (m:ℝ)^2 * ((p.fee univ).value Set.univ - (p.fee univ).value (inputs n)) ≤
      constant * 4^m := by
  refine ceiling p (fun j => le_min (h j) ?_) (min_le_right _ _)
  rw [← Moments.rows n]
  exact card_le_univ _

theorem one (p : Model n I) (h : ∀ j, (p.row j).points.card ≤ k) (hk : k ≤ 2^n)
    {S : Pool n} (hs : inputs n ⊆ S) (f : BooleanFunction n) :
    (k:ℝ)^2 * p.total univ S f ≤ constant * 4^k := by
  rw [Model.total_eq]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub
    ((p.fee univ).mono (Set.subset_univ _)) ((p.fee univ).mono hs)) (sq_nonneg _)).trans
    (ceiling p h hk)

end QGCT.Cuts
