module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Packing many labels into a small set of coordinates

A finite averaging argument gives `2^n` words over `4k` symbols, each of
length `4kn`, such that distinct words agree in at most `4n` coordinates.
This elementary estimate makes the dimension in the projector construction
explicit. We take the sample space to contain all arrays.
-/

@[expose] public section
noncomputable section

namespace QGCT.Packing

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X] {q d : ℕ}

def agreeCount (a : Fin d → X → Fin q) (i j : X) : ℕ :=
  (univ.filter fun t => a t i = a t j).card

def weight (i j : X) (h : X → Fin q) : ℝ := if h i = h j then 2 else 1

lemma one_column {i j : X} (hij : i ≠ j) (hq : 0 < q) :
    ∑ h : X → Fin q, weight i j h =
      (Fintype.card (X → Fin q) : ℝ) * (1 / (q : ℝ) + 1) := by
  let e := Equiv.piSplitAt i (fun _ : X => Fin q)
  have haux (x : {t : X // t ≠ i} → Fin q) :
      ∑ b : Fin q, weight i j (e.symm (b, x)) = (q : ℝ) + 1 := by
    have test (b : Fin q) : weight i j (e.symm (b, x)) =
        1 + (if b = x ⟨j, hij.symm⟩ then (1:ℝ) else 0) := by
      by_cases he : b = x ⟨j, hij.symm⟩ <;>
        norm_num [weight, e, Equiv.piSplitAt_symm_apply, hij.symm, he]
    simp [test, sum_add_distrib]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm, Fintype.card_congr e,
      Fintype.card_prod, Fintype.card_fin]
  simp only [haux, sum_const, card_univ, nsmul_eq_mul, Nat.cast_mul]
  have : (q : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma all_columns {i j : X} (hij : i ≠ j) (hq : 0 < q) (d : ℕ) :
    ∑ a : Fin d → X → Fin q, (2 : ℝ) ^ agreeCount a i j =
      (Fintype.card (Fin d → X → Fin q) : ℝ) * (1 / (q : ℝ) + 1) ^ d := by
  have h (a : Fin d → X → Fin q) :
      (2 : ℝ) ^ agreeCount a i j = ∏ t : Fin d, weight i j (a t) := by
    unfold weight
    rw [prod_ite]
    simp [agreeCount]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin d) (b : X → Fin q) => weight i j b)]
  simp only [one_column hij hq, prod_const, card_univ, Fintype.card_fin, mul_pow,
    Fintype.card_fun, Nat.cast_pow]

lemma power_estimate (hq : 0 < q) (n : ℕ) :
    (1 / (q : ℝ) + 1) ^ (q * n) ≤ (2 : ℝ) ^ (2 * n) := by
  rw [pow_mul, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / q)) q).trans ?_
  rw [← Real.exp_natCast_mul, mul_one_div, div_self (by positivity : (q : ℝ) ≠ 0)]
  linarith only [Real.exp_one_lt_d9]

def score (a : Fin d → X → Fin q) : ℝ :=
  ∑ i : X, ∑ j : X, if i = j then 0 else (2:ℝ) ^ agreeCount a i j

lemma score_le {n : ℕ} (hX : Fintype.card X ≤ 2 ^ n) (hq : 0 < q) :
    ∑ a : Fin (q*n) → X → Fin q, score a ≤
      ∑ _a : Fin (q*n) → X → Fin q, (2 : ℝ) ^ (4 * n) := by
  let Ω := Fin (q*n) → X → Fin q
  have hp (i j : X) :
      (∑ a : Ω, if i = j then 0 else (2 : ℝ) ^ agreeCount a i j) ≤
      (Fintype.card Ω : ℝ) * 2 ^ (2 * n) := by
    by_cases hij : i = j
    · simp only [hij, ite_true, sum_const_zero]
      positivity
    · simp only [ite_eq_right hij]
      rw [all_columns hij hq]
      exact mul_le_mul_of_nonneg_left (power_estimate hq n) (by positivity)
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ _i : X, ∑ _j : X, (Fintype.card Ω : ℝ) * 2 ^ (2*n) := by
        apply sum_le_sum
        intro i _
        rw [sum_comm]
        exact sum_le_sum fun j _ => hp i j
    _ = (Fintype.card X : ℝ)^2 * ((Fintype.card Ω : ℝ) * 2 ^ (2*n)) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ ((2 : ℝ)^n)^2 * ((Fintype.card Ω : ℝ) * 2 ^ (2*n)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hX) 2)
        (by positivity)
    _ = _ := by
      rw [← pow_mul, sum_const, card_univ, nsmul_eq_mul, mul_left_comm,
        ← pow_add, show n*2 + 2*n = 4*n by omega]

lemma pair_le_score (a : Fin d → X → Fin q) {i j : X} (hij : i ≠ j) :
    (2 : ℝ) ^ agreeCount a i j ≤ score a := by
  let f : X → X → ℝ := fun i j => if i = j then 0 else (2:ℝ) ^ agreeCount a i j
  have h (x y : X) : 0 ≤ f x y := by unfold f; split <;> positivity
  have hp := single_le_sum (f := f i) (fun y _ => h i y) (mem_univ j)
  have hq := single_le_sum (f := fun x => ∑ y, f x y)
    (fun x _ => sum_nonneg fun y _ => h x y) (mem_univ i)
  simpa only [f, ite_eq_right hij, score] using hp.trans hq

/-- One finite array works for all distinct pairs. -/
theorem exists_array {n : ℕ} (hX : Fintype.card X ≤ 2 ^ n) (hq : 0 < q) :
    ∃ a : Fin (q*n) → X → Fin q, ∀ i j, i ≠ j → agreeCount a i j ≤ 4*n := by
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty (score_le hX hq)
  refine ⟨a, fun i j hij => ?_⟩
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp ((pair_le_score a hij).trans ha)

end QGCT.Packing
