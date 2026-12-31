module

public import QGCT.Cuts.Singleton

/-!
# Collecting every pattern on the settled inputs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def tries (i : ℕ) := 2^i * (i+1)

abbrev Draws (n i : ℕ) := Fin (tries i) → BooleanFunction n

def samples (n i : ℕ) : Law (Draws n i) :=
  Law.independent fun _ => coin (BitString n)

def Complete (A : Finset (BitString n)) {i : ℕ} (z : Draws n i) :=
  ∀ B ∈ A.powerset, ∃ j, Match A (z j) (flag B)

theorem miss_rate {p : ℝ} {m : ℕ} (hp : 0 ≤ p) (he : 1 = (m:ℝ) * p) (hl : 0 ≤ 1-p) :
    (1-p)^m ≤ 1/2 := by
  have hu := one_add_mul_le_pow (show -2 ≤ p by linarith) m
  rw [← he] at hu
  have ht : (1-p)^m * (1+p)^m ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg p])
  linarith only [ht,mul_le_mul_of_nonneg_left hu (pow_nonneg hl m)]

theorem missed (A : Finset (BitString n)) {i : ℕ} (ha : A.card = i)
    (g : BooleanFunction n) :
    (samples n i).prob (fun z => ∀ j, ¬ Match A (z j) g) ≤ (1/2:ℝ)^(i+1) := by
  let μ := coin (BitString n)
  let P := fun b => Match A b g
  have hh : 1 = ((2^i:ℕ):ℝ) * μ.prob P := by
    simpa [μ,P,ha] using fair_match A g
  have hl : 0 ≤ 1 - μ.prob P := by rw [← μ.pr_not]; exact μ.pr_nonneg _
  have he := miss_rate (μ.pr_nonneg P) hh hl
  rw [samples,Law.all _ (fun _ b => ¬ Match A b g),prod_const,card_univ,Fintype.card_fin]
  change (μ.prob (fun b => ¬ P b)) ^ tries i ≤ _
  rw [μ.pr_not,tries,pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hl _) he _

theorem complete_rate (A : Finset (BitString n)) {i : ℕ} (ha : A.card = i) :
    1/2 ≤ (samples n i).prob (Complete A) := by
  let P (B : Finset (BitString n)) (z : Draws n i) := ∀ j, ¬ Match A (z j) (flag B)
  have h : (samples n i).prob (fun z => ¬Complete A z) ≤
      ∑ B ∈ A.powerset, (samples n i).prob (P B) := by
    have he (z : Draws n i) : ¬ Complete A z ↔ ∃ B ∈ A.powerset, P B z := by
      simp [Complete,P]
    exact ((samples n i).pr_congr he).le.trans ((samples n i).union _ P)
  rw [Law.pr_not] at h
  have hh := h.trans (sum_le_sum (fun B _ => missed A ha (flag B)))
  rw [sum_const,nsmul_eq_mul,card_powerset,ha,Nat.cast_pow,Nat.cast_ofNat,
    pow_succ',mul_left_comm,← mul_pow] at hh
  norm_num at hh
  linarith

end QGCT.Cuts
